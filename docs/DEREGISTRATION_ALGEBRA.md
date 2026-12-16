# Algebraic Foundations for Hook-Free Plugin Deregistration (Verified Specification & Implementation)

> **Status:** **Implemented and verified in this checkout.**
>
> - **Guarded kernel (`cordis.core`):** `impl/core/src/cordis/core.clj` remains **completely untouched**, passing `proofs/bindings/core/check --mutations` and `clojure -Srepro -M:test`.
> - **Formal Lean 4 verification (`proofs/CordisHost/`):** All 11 modules (`Program`, `Slot`, `Compiler`, `Probe`, `Lifecycle`, `Quiescence`, plus the 5 new modules `Separation`, `Drain`, `Reconcile`, `Capability`, `HostRefinement`) compile under Lean 4.24.0 with `--trust=0`, `-DautoImplicit=false`, `-DwarningAsError=true`, zero `sorry`, and pass `Cordis.AxiomAudit.check` using only standard Lean axioms (`4,191` declarations, `1,838` theorems across `CordisHost`).
> - **Differential conformance (`proofs/bindings/host/check`):** `CordisHostCheck` exposes all 15 executable JSON-lines oracle endpoints (including `separation`, `drain`, `reconcile`, `capability`, `hostRefinement`), passing **501 differential checks with 0 mismatches** against the Clojure host.
> - **Zero-dependency Clojure host (`impl/application/src/`):** Implemented in `cordis.capability`, `cordis.resources`, `cordis.registry`, `cordis.plugin_files`, and `cordis` with zero added Maven dependencies in `impl/application/deps.edn`, plus an opt-in SCI adapter (`impl/application/sci-src/cordis/sci_evaluator.clj` + `:sci` / `:sci-test` aliases in root `deps.edn`).
> - **Stateful plugin migration (`impl/application/plugins/`):** All 9 stateful plugins (`llm/attachments`, `llm/events`, `llm/authoring`, `llm/gui-modifier`, `llm/runs`, `llm/subagents`, `llm/provider/openai`, `llm/server-owner`, `rodeo/thread-search`) are migrated onto declarative host-managed `:resources`, have zero remaining `current-plugin-state` references, and pass `:host-managed` capability verification (`clojure -Srepro -M:host-test`, `clojure -Srepro -M:plugin-test`, and `thread-search-worker-test`).

---

## 0. Architectural Context & Design Principle

In the Cordis paper, each effect $e : S \to S \times (S \to S)$ yields an execution-specific inverse whose correctness (exact observational recovery, observational congruence, and cross-plugin commutation) is assumed. In practice, plugin-authored deregistration hooks (`dispose()` closures) fail due to non-invertible/non-commutative updates, unmanaged stateful resources, interleaved concurrency/failure, and ambient global mutations.

Our principle is **invertibility and handle conservation by construction**:
- **Ordered transforms** remain in the verified free-layer `Slot` algebra (`CordisHost.Slot`: `removeLayer_addLayer_exact`, `addLayer_commute_distinct` for fixed ranks).
- **Exclusive-key contributions** (`:cordis/resources` and first-class dispatch tables) are governed by **Algebra 1 (`CordisHost.Separation`)** on a dedicated `:ownership :disjoint` slot kind.
- **Per-incarnation lifetime, atomic stop claiming, and dependency pinning** are governed by **Algebra 2 (`CordisHost.Drain`)**.
- **Incarnation-indexed convergence, unified overlap/exclusive coordination, and per-ticket handle conservation** are governed by **Algebra 3 (`CordisHost.Reconcile`)**.
- **Wiring-time vs. latent runtime effect bounds and unforgeable host-issued artifact provenance** are governed by **Algebra 4 (`CordisHost.Capability`)**.
- **Small-step host concurrency, request admission, graceful close, and kernel simulation witness to unchanged `cordis.core`** are governed by **Section 5 (`CordisHost.HostRefinement`)**.

---

## 1. Algebra 1 — Disjoint-Ownership Contribution Algebra (`CordisHost.Separation`)

### 1.1 Natural-Language Specification

Ordered `Slot` layers allow higher-ranked plugins to overwrite or wrap lower-ranked ones. By contrast, `:cordis/resources` and first-class dispatch maps (replacing Clojure's global `defmulti`/`defmethod` and `extend-protocol`) require **exclusive key ownership**: combining two contributions succeeds if and only if their key domains are disjoint (checking key presence via `contains?`/`find`, so a bound `nil` value still occupies its key). Removing a contribution subtracts its exact key domain without disturbing any surviving plugin.

Because an arbitrary whole-map `:accepts?` predicate or an ordinary `:assoc`/`:transform` layer can break order-independence and subtraction, disjoint ownership is enforced via a **dedicated slot constructor & policy** (`:ownership :disjoint`):
- Fixes compatible underlying `Slot` options (`unmodifiable = false`, `allowConstraintRewrite = false`, whole-map `accepts = (constantly true)`) and protects `:ownership :disjoint`, its base, and its entry validator across renewal in `Lifecycle`.
- Supplies a total, deterministic, pure **per-entry validator** `entryAccepts : K → V → Bool` that respects the chosen value equivalence.
- Restricts the operation grammar exclusively to `:assoc-unique` and `:merge-unique` (checked both during descriptor validation *after* placement `:override` remapping for parent and children, and inside `applyLayer`/`layer-op`).
- **Clojure map & key normalization (prevents `ClassCastException`):** Rejects ALL `Sorted` maps (including default-comparator `sorted-map`, where `(contains? (sorted-map :x nil) "x")` throws `ClassCastException`) and requires plain Clojure persistent hash/array maps (`PersistentHashMap` / `PersistentArrayMap`, never `Sorted`), with value-equal scalar keys (`keyword?`, `string?`, `integer?`, `boolean?`).
- **Deterministic multi-error & same-key precedence:** Entries in each contribution are inspected in a shared canonical total order (`keyLt : K → K → Bool`), with exact deterministic error precedence:
  1. `.disjointOpForbidden` (layer operation kind is not `:assoc-unique`/`:merge-unique`),
  2. `.invalidEntry` (first `keyLt`-least key `(k, v)` failing `entryAccepts k v = false` — checked before collision so invalid entries fail locally even if the same key is also occupied),
  3. `.keyConflict` (first `keyLt`-least key `k` already present in the accumulated map).

Whole-graph constraints (`SpecMapWF`: dependency closure, acyclicity, conflict-key disjointness) are checked once at the final quiescent transaction boundary, never as per-layer slot predicates.

### 1.2 Formal Definition

Let `K` have `DecidableEq K` and a strict total order `keyLt : K → K → Bool`, and `V` be a value type (`nil` values in Clojure map to `some nil`, distinct from `none`).

- **Carrier & Setoid:** `ContribMap K V := { entries : List (K × V) // (entries.map Prod.fst).Nodup }` with `lookup : ContribMap K V → K → Option V` and extensional equivalence:
  $$m_1 \approx m_2 \;\;:\Longleftrightarrow\;\; \forall k : K,\; \mathrm{lookup}\ m_1\ k = \mathrm{lookup}\ m_2\ k.$$
  *(Clojure `seq` iteration order is explicitly excluded from `≈`.)*
- **Unit, Domain, Separation, Combine, Subtract:**
  - `empty := ⟨[], .nil⟩`, `dom m := m.entries.map Prod.fst`.
  - `m₁ ⊥ m₂ :↔ ∀ k, ¬((lookup m₁ k).isSome ∧ (lookup m₂ k).isSome)`.
  - `combine m₁ m₂ : Option (ContribMap K V)` returns `some (m₁ ∪_disj m₂)` iff `m₁ ⊥ m₂`, else `none`.
  - `subtract m ks` keeps `(k, v) ∈ m.entries` iff `k ∉ ks`.
- **Enriched Disjoint Diagnostics & Exact Projection to `CordisHost.Slot.EvalResult`:**
  ```
  DisjointError :=
    | disjointOpForbidden (target : SlotKey) (rank : Rank)
    | invalidEntry (target : SlotKey) (key : K) (rank : Rank)
    | keyConflict (target : SlotKey) (key : K) (priorOwner : Option LayerId) (rank : Rank)
  ```
  `evalDisjointSlot` tracks `(map : ContribMap K V, owners : K → Option LayerId)` across rank-sorted layers, inspecting each layer in the precedence order above (with entries ordered by `keyLt`), returning `Except DisjointError (ContribMap K V)`.
  In the underlying `CordisHost.Slot` encoding (`accepts = constantly true`, `transform : Val → Option Val`), a disjoint layer's `transform` returns `some m'` on success and `none` on any `DisjointError`, so `CordisHost.Slot.applyLayer` produces `.err .failed (some rank)` on error! Accordingly, the verified projection is:
  ```
  projectToSlotResult : Except DisjointError (ContribMap K V) → Slot.EvalResult (ContribMap K V)
    | .ok m    => .ok m fixedDisjointOpts
    | .error e => .err .failed (some e.rank)
  ```
  matching `CordisHost.Slot.applyLayer` literally!
- **Indexed Family Fold:** Operates on a fixed finite **indexed family** `L : List (LayerId × Rank × ContribMap K V)` with distinct IDs and distinct ranks (preserving multiplicity so two distinct layers with identical nonempty maps collide).

### 1.3 Algebraic Laws (Proof Obligations in `CordisHost.Separation`)

1. **Setoid Congruence:** `m₁ ≈ m₁' ∧ m₂ ≈ m₂'` preserves `⊥`, `combine` definedness and `≈`-output, and `subtract · S`.
2. **Identity:** `combine empty m ≈ m` and `combine m empty ≈ m` (always `some`).
3. **Separation Iff Definedness:** `(combine m₁ m₂).isSome ↔ m₁ ⊥ m₂`.
4. **Commutativity & Associativity:** `combine` is commutative and associative in both definedness and `≈`-output.
5. **Exact Cancellation:** If `combine m₁ m₂ = some m`, then `subtract m (dom m₁) ≈ m₂` and `subtract m (dom m₂) ≈ m₁`.
6. **Cross-Contribution Commutation:** For pairwise disjoint `s, a, b`, `((combine s a).bind (combine · b)).map (subtract · (dom a))` agrees with `combine s b` up to `≈`.
7. **Disjoint-Slot Adequacy, Diagnostic Determinism, & Indexed Permutation Invariance:**
   For any `DisjointSlot` (constructed with compatible fixed `Slot` options, base `b` whose entries satisfy `entryAccepts`, and an indexed family `L` of unique-merge layers with distinct IDs and distinct ranks):
   - **Iff Characterization:** `evalDisjointSlot b entryAccepts L` returns `.ok m` iff (i) `b` and all `cᵢ` are pairwise disjoint across distinct indices (`∀ i, b ⊥ cᵢ` and `∀ i ≠ j, cᵢ ⊥ cⱼ`) AND (ii) every `(k, v)` in every `cᵢ` satisfies `entryAccepts k v = true`.
   - **Eager/Delayed & Exact `Slot` Projection Agreement:** Eager tail-append and delayed full replay produce identical `Except DisjointError` diagnostics (matching canonical `keyLt` order, `.invalidEntry`-before-`.keyConflict` precedence, and exact `priorOwner`), AND `projectToSlotResult (evalDisjointSlot ...)` equals `CordisHost.Slot.slotResult` identically—preserving `SlotWF` and `removeLayer_addLayer_exact`.
   - **Indexed Permutation Invariance:** For any permutation `L'` of `L` (including arbitrary injective reassignment of distinct ranks), `evalDisjointSlot` succeeds on `L` iff it succeeds on `L'`, and on success their maps are `≈`-equivalent.
   - **Exact Layer Removal:** If `evalDisjointSlot b entryAccepts L = .ok m`, removing index `i` always succeeds and yields `.ok m'` with `m' ≈ subtract m (dom cᵢ)`.

### 1.4 Ownership Unit, Probes, and Quiescence-Aware Resource-Dependency Cascade

- **Ownership unit:** Each attached handle (and child fiber) owns its distinct layer IDs `[handle target]` / `[handle :child idx target]`. Two active handles claiming the same resource ID on `:cordis/resources` collide and fail. During multi-handle reload, `teardown-for-reload` removes all replaced handles' layers in the tentative cut before re-inserting the replacement family.
- **Three-way probe classification:**
  1. *Permanent local failures* on `:ownership :disjoint` slots — all three monotonic failures on a fixed surviving prefix: (a) `.disjointOpForbidden`, (b) `.invalidEntry`, and (c) `.keyConflict`. Probes report these immediately rather than deferring via `deferred-min-ranks`.
  2. *Repairable ranked predicate failures* on ordinary slots retain existing `CordisHost.Probe.deferred-min-ranks` behavior.
  3. *Whole-graph constraints* (`SpecMapWF`: closed `:depends-on`, acyclic `:depends-on`, adapter existence/schema, conflict-key disjointness) are checked **once after the complete tentative edit reaches quiescence**.
- **Quiescence-aware inflationary cascade closure:**
  - *Cascade (`:cascade? true`):* Computes the **terminating inflationary closure** over finite handle sets starting from `S₀ = {root}`: at each iteration $k$, run tentative quiescence teardown for $S_k$ to find the exact set of lost resources `lostRes(S_k)` (including resources dropped because an intermediate handle $H$ only `:require`d an entrypoint of $R$ and became dormant), then set:
    $$S_{k+1} = S_k \cup \mathrm{entrypointDependents}(S_k) \cup \mathrm{ownersOfActiveResourcesDependingOn}(\mathrm{lostRes}(S_k)).$$
    Inflation over the finite handle set guarantees termination in at most `|handles|` iterations, with the postcondition that **zero active dangling resource dependencies remain** in the resulting cut.
  - *Non-cascade (`:cascade? false`):* After ordinary `cordis.core` quiescence teardown of the root handle (which already unloads any fiber that became dormant), if any **still-active** resource `B` in the tentative cut depends on a lost resource `A ∈ lostRes({root})`, non-cascade detach fails with `{:reason :resource-dependency-in-use}` and rolls back.

---

## 2. Algebra 2 — Epoch-Pinned Lease & Drain Algebra (`CordisHost.Drain`)

### 2.1 Natural-Language Specification

Every allocated resource incarnation `i : InstId` owns a **Lease Gate** enforcing five guarantees:
1. **Explicit acquisition & pre-open reservation:** An incarnation begins in `reserved` while its dependency pins are bound and its adapter `prepare` executes. If `prepare` fails with zero acquired tickets (`abortedNoAlloc`), the host atomically transitions it to `abortedNoAlloc` and releases its outgoing `depLeases`; if `prepare` fails with partial tickets, those tickets are stopped first.
2. **External vs. Dependency Leases:** External callers (`extLeases`) and dependent incarnations (`depLeases`) are tracked separately.
3. **Atomic single-winner `Stopping` claim:** Transitioning to `stopping` is an atomic compare-and-swap claimed by at most one thread outside retryable `swap!` callbacks; only the unique winner runs `stop!` and records per-ticket outcomes plus explicit `adapterStopConfirmed`.
4. **Dependency-completion barrier:** No incarnation can enter `stopping` (normal OR forced!) while `depLeases ≠ []`.
5. **Two explicit per-adapter timeout policies:**
   - **`quarantine` (default):** Timeout at `now ≥ deadline` moves `draining → quarantined` (`stopClaims` stays `0`). Physical `stop!` never runs until all external and dependency leases genuinely release. Strict no-use-after-close holds.
   - **`forceDestroy` (opt-in only for safely killable external resources, e.g., OS subprocesses, and ONLY when `depLeases = []`):** Timeout at `now ≥ deadline` with `depLeases = []` atomically claims `stopping true` and runs forced cancellation/kill. On direct close (`ConfirmCloseAndReleaseDeps`), a forced-stopped dependent discharges its own outgoing `depLeases` only with `rec.tickets = []` and explicit `adapterConfirmed` (certifying that all outstanding work can no longer use its providers); if stop fails or returns `.stopUnknown`, outgoing `depLeases` stay pinned until explicit fault recovery (`ResolveFaultAndReleaseDeps` with `rec.tickets = []` and `StopEvidence`: either retried `adapterConfirmed`, preserving the no-outstanding-provider-use guarantee, or explicit `operatorForceAck`, which intentionally accepts abandoned work).

### 2.2 Formal Definition

- **Timeout policy:** `TimeoutPolicy := quarantine | forceDestroy`.
- **Gate phase (9 explicit phases):**
  ```
  DrainPhase := reserved | abortedNoAlloc | open | draining (deadline : Nat)
              | quarantined | stopping (forced : Bool) | closed
              | stopFailed (err : StopErr) | stopUnknown
  ```
- **Gate state:**
  ```
  LeaseGate := {
    incarnation   : InstId,
    timeoutPolicy : TimeoutPolicy,
    phase         : DrainPhase,
    nextSeq       : Nat,
    extLeases     : List Nat,
    depLeases     : List InstId,
    stopClaims    : Nat
  }
  ```
- **Initial state:** `Gate.reserve inc pol := ⟨inc, pol, .reserved, 0, [], [], 0⟩`.
- **Atomic Gate Transitions (`GateStep`):**
  1. `activate g`: `reserved → open`.
  2. `abortUnused g`: `reserved → abortedNoAlloc` (requires `extLeases = [] ∧ depLeases = [] ∧ stopClaims = 0`).
  3. `abortWithPartial g`: `reserved → stopping false` (requires `extLeases = [] ∧ depLeases = []`, sets `stopClaims := 1`).
  4. `acquireExt g`: enabled iff `g.phase = .open`; allocates `s := g.nextSeq`, prepends `s` to `extLeases`, increments `nextSeq`.
  5. `releaseExt g inc s`: enabled iff `inc = g.incarnation ∧ s ∈ g.extLeases`; removes `s` from `extLeases` (stale `inc` or absent `s` is a no-op).
  6. `acquireDep g depInst`: enabled iff `g.phase = .open ∧ depInst ∉ g.depLeases`; adds `depInst` to `depLeases`.
  7. `releaseDep g inc depInst`: enabled iff `inc = g.incarnation ∧ depInst ∈ g.depLeases`; removes `depInst` from `depLeases` *(invoked ONLY atomically inside the host's `ConfirmCloseAndReleaseDeps` (with `adapterConfirmed`), `AbortUnusedAndReleaseDeps` (zero tickets), or `ResolveFaultAndReleaseDeps` (with `StopEvidence`: retried `adapterConfirmed` or explicit `operatorForceAck`))*.
  8. `beginDrain g deadline`: enabled iff `g.phase = .open`; sets `phase := .draining deadline`.
  9. `claimNormalStop g`: enabled iff `(g.phase = .draining _ ∨ g.phase = .quarantined) ∧ g.extLeases = [] ∧ g.depLeases = []`; sets `phase := .stopping false`, `stopClaims := g.stopClaims + 1`.
  10. `triggerTimeout g now`: enabled iff `g.phase = .draining deadline ∧ now ≥ deadline ∧ (g.extLeases ≠ [] ∨ g.depLeases ≠ [])`:
      - if `g.timeoutPolicy = .quarantine ∨ g.depLeases ≠ []`: sets `phase := .quarantined` (`stopClaims` stays `0`).
      - if `g.timeoutPolicy = .forceDestroy ∧ g.depLeases = []`: sets `phase := .stopping true`, `stopClaims := g.stopClaims + 1`.
  11. `completeStop g outcome`: enabled iff `g.phase = .stopping _`:
      - `.confirmed` → `phase := .closed`
      - `.failed err` → `phase := .stopFailed err`
      - `.unknown` → `phase := .stopUnknown`
- **Well-formedness invariant (`GateWF g`):**
  - `g.extLeases.Nodup`, `∀ s ∈ g.extLeases, s < g.nextSeq`, `g.depLeases.Nodup`.
  - `g.phase ∈ {.reserved, .abortedNoAlloc} → g.extLeases = [] ∧ g.depLeases = [] ∧ g.stopClaims = 0`.
  - `g.phase ∈ {.open, .draining _, .quarantined} → g.stopClaims = 0`.
  - `g.phase ∈ {.stopping _, .closed, .stopFailed _, .stopUnknown} → g.stopClaims = 1`.
  - `g.phase = .stopping false → g.extLeases = [] ∧ g.depLeases = []`.
  - `g.phase = .stopping true → g.timeoutPolicy = .forceDestroy ∧ g.depLeases = []`.

### 2.3 Algebraic Laws (Proof Obligations in `CordisHost.Drain`)

1. **Inductive Invariant:** `Gate.reserve` satisfies `GateWF`, and every `GateStep` preserves `GateWF`.
2. **Admission Closure:** Whenever `g.phase ≠ .open`, both `acquireExt` and `acquireDep` are disabled.
3. **Dependency-Barrier Safety:** Neither `claimNormalStop` nor forced `triggerTimeout` is enabled when `g.depLeases ≠ []`.
4. **Strict No-Use-After-Close (`quarantine` policy):** When `g.timeoutPolicy = .quarantine`, `g.stopClaims = 1` is reachable only with `extLeases = [] ∧ depLeases = []`, and both remain empty forever afterward.
5. **At-Most-Once Stop Claim:** Across every reachable trace, `g.stopClaims ≤ 1`, and `g.stopClaims = 1 ↔ g.phase ∈ {.stopping _, .closed, .stopFailed _, .stopUnknown}`.
6. **Commutativity of Concurrent Releases & Stale-Token Safety:** Distinct valid `releaseExt`/`releaseDep` transitions commute; stale-incarnation or duplicate releases leave `g` unchanged.
7. **Strict Transition-Count Measure:**
   ```
   drainSteps g :=
     match g.phase with
     | .draining _  => g.extLeases.length + g.depLeases.length + 3
     | .quarantined => g.extLeases.length + g.depLeases.length + 2
     | .stopping _  => g.extLeases.length + 1
     | _            => 0
   ```
   From any `draining`, `quarantined`, or `stopping` state, **every** valid `releaseExt` (including late releases in `.stopping true`), `releaseDep`, `triggerTimeout` (both quarantine and forced), `claimNormalStop`, and `completeStop` strictly decreases `drainSteps`. *Liveness is conditional on cooperative lease release, confirmed dependent closure, bounded `stop!` completion, and fair driver execution.*

### 2.4 Async Handoff, Linearized Periodic Registration, & Ref-Counted Pin Transfer

- **One-shot async tasks (`submit-leased!` / `schedule-once-leased!`):** Each task owns an atomic 4-state handoff cell (`queued | running | cancelled | finished`) paired with one acquired external lease:
  1. Acquire lease **before** enqueueing; if enqueue throws/rejects → release immediately.
  2. Pre-start cancel executes CAS `queued → cancelled`; **only the CAS winner** releases immediately.
  3. Worker entry executes CAS `queued → running`; winner runs user work in `try`/`finally`, setting `finished` and releasing in `finally` (including on exception).
- **Linearized periodic registration (`schedule-periodic-leased!`):** Periodic registrations share the **same lock/linearization point** as the scheduler gate's `open → draining` transition:
  - `registerPeriodic` atomically checks `gate.phase = .open` and adds the cancellable handle to the scheduler's registration set (rejecting if `phase ≠ .open`).
  - `beginDrain` atomically flips `open → draining` AND takes ownership of the registration set under that same lock, immediately cancelling future triggers of every registered task (so no concurrent registration can ever miss the cancellation sweep!).
  - Individual executing ticks acquire an `extLease` (no-op exit if draining) and release in `finally` (including on exception).
- **Ref-counted pin cloning for chained/async work:** A parent request never copies a raw `RequestPin` to a child thread or deferred callback! Instead, `clonePin(pin)` atomically increments `pin.refCount` (enabled only while `pin.refCount > 0`) *before* submitting/deferring work; the child (or `after-commit!`/`after-rollback` finally guard) calls `releasePin(pin)` in `finally`, and underlying `extLeases` release **only when `pin.refCount` reaches `0`**.

---

## 3. Algebra 3 — Incarnation-Indexed Resource Reconciliation & Ticket Conservation Algebra (`CordisHost.Reconcile`)

### 3.1 Natural-Language Specification & Per-Ticket Accounting

The host separates `current : ResId ⇀ InstId` from `store : InstId ⇀ IncarnationRecord` and an explicit **`ticketLedger : List (TicketId × TicketRecord)`** with monotonic, never-rolled-back counters `nextInst : Nat` and `nextTicket : Nat`:
- **`TicketRecord := { owner : InstId, state : acquired | confirmedReleased | releaseFailed err | releaseUnknown }`.**
- **`AcquireTicket inst`**: pre-registers a fresh `tid := nextTicket` in `ticketLedger` (`{owner := inst, state := .acquired}`) and appends `tid` to `store[inst].tickets` **before** invoking the physical OS/JVM allocator! *(Clojure adapter contract: if physical allocation fails before producing a handle, the adapter confirms zero allocation and removes `tid` as `.confirmedReleased`; if interrupted after physical allocation and immediate cleanup fails or is unknown, the adapter records `.releaseFailed` / `.releaseUnknown` on that already-owned `tid` before returning—so no physical handle can ever escape without a ledger owner!)*
- **`ReleaseTicket inst tid outcome`** (guarded, terminal on confirmation, and atomic with owner list update!): enabled **iff** `lookup ticketLedger tid = some trec ∧ trec.owner = inst ∧ trec.state ≠ .confirmedReleased ∧ tid ∈ store[inst].tickets`. Updates `ticketLedger[tid].state := outcome`, **and when `outcome = .confirmedReleased`, atomically removes `tid` from `store[inst].tickets` in the same step**. Once `.confirmedReleased`, `tid` is strictly terminal (duplicate/late acknowledgments are no-ops and can never reopen it, preserving Clause 7 inductively!).
- **Stop-release evidence:** `StopEvidence := adapterConfirmed | operatorForceAck` (`adapterConfirmed` certifies via the adapter that outstanding physical work can no longer use providers; `operatorForceAck` is an explicit operator-authorized forced-loss override acknowledging unconfirmed/abandoned work).
- **`ConfirmCloseAndReleaseDeps inst (adapterStopConfirmed : Bool)`**: enabled iff `rec.gate.phase = .stopping _ ∧ rec.tickets = [] ∧ adapterStopConfirmed = true` (evidence `adapterConfirmed`)! Atomically transitions `rec.gate.phase := .closed` AND removes `inst` from `store[i_d].gate.depLeases` for every `(d, i_d) ∈ rec.depInsts` in one host transition.
- **`ResolveFaultAndReleaseDeps inst (evidence : StopEvidence)`**: explicit fault-recovery transition enabled iff `rec.gate.phase ∈ {.stopFailed _, .stopUnknown} ∧ rec.tickets = []` (after retried `ReleaseTicket` confirms every outstanding ticket, accompanied by either retried `adapterConfirmed` or explicit `operatorForceAck`!). Atomically transitions `rec.gate.phase := .closed` AND removes `inst` from `store[i_d].gate.depLeases` for every `(d, i_d) ∈ rec.depInsts`, unblocking any retiring ancestor that was pinned by `inst`.
- **`AbortUnusedAndReleaseDeps inst`**: enabled iff `rec.gate.phase = .reserved ∧ rec.tickets = []`; atomically sets `rec.gate.phase := .abortedNoAlloc` AND removes `inst` from `store[i_d].gate.depLeases` for every `(d, i_d) ∈ rec.depInsts`.

#### Scope of Adapters & Isolation Contract
- `EffectiveSpec := { owner, adapter, adapterVersion, callbackVersion, config, depSet, overlap, conflictKey }` (`exclusive ⇒ conflictKey.isSome`).
- **Passive-adapter scope:** The verified model and all 5 built-in host adapters (`:state-cell`, `:executor`, `:scheduler`, `:http-client`, `:process-table`) are **passive adapters** whose `prepare(spec, depEnv)` allocates private handles outside retryable `swap!` without mutating kept providers or exposing externally visible side effects, whose `abortPrivate` likewise does not mutate kept providers, and for which atomic publication IS activation (active post-publication listeners/pollers with separate activation failure are explicitly outside this specification's adapter scope).
- Physical `conflictKey` exclusion is enforced per coordinator, or via a shared JVM-wide `ConflictArbiter` passed to participating applications.

#### Unified, Exhaustive, Fenced Coordinator

Given `ReconcileWF st`, validated `SpecMapWF D`, and acquired `activeTx = some { txId, expectedRev := st.published.revision }`:

1. **Compute restart closure on captured old graph:** `affected`, `toKeep`, `toStop := topoSortStop(oldCapturedGraph, affected)`, `toStart := topoSortStart(D, dom(D) \ toKeep)`.
2. **Compute physical blockers (exhaustive):** `directBlockers`, `blockerClosure` (upward closure along `depLeases`), `blockedStarts` (upward closure in `D`).
3. **Execute ONE of two exhaustive branches:**
   - **Branch A (`blockedStarts = []` — Atomic Prepare–Publish–Drain):**
     1. *Prepare privately:* For each `(id, spec) ∈ toStart` in `topoSortStart` order: `ReserveInst` → `BindDep` (for each `d ∈ spec.depSet`) → adapter `prepare` (`AcquireTicket`) → `StageReady` (`origin = .staged`, `phase = .open`).
        - **On failure of step $k$ (`i`):**
          - First settle failing `i`: if `i.tickets = []`, execute `AbortUnusedAndReleaseDeps i`; if `i.tickets ≠ []`, execute `abortWithPartial i` → `ReleaseTicket` on each `tid ∈ i.tickets` → `ConfirmCloseAndReleaseDeps i true` (if all confirm & stop confirmed) else `FailStop i` (retaining `i` and outgoing pins).
          - Immediately transfer **every** abandoned staged record `s` (`0 .. k-1`) to `origin := .retiring` and transition its `.open` gate to `.draining deadline` (even if pinned by a failed dependent—`beginDrain` is legal while pinned, while `claimNormalStop` waits for `depLeases = []`!).
          - Sweep abandoned retiring records in reverse startup order (`k-1` down to `0`): for each leaf `s` (`s.gate.depLeases = []`), execute `claimNormalStop` → `ReleaseTicket` on each `tid ∈ s.tickets` → `ConfirmCloseAndReleaseDeps s true` (or `FailStop s`, retaining outgoing pins; any pinned ancestor stays in `store` as `.retiring`/`.draining` owned by the background retirement manager, which automatically claims stop once `ResolveFaultAndReleaseDeps` discharges the pinning fault!).
          - Release `activeTx`, returning **Branch A Prepare Abort**.
     2. *Single Atomic Publication Point* (fenced by `activeTx.expectedRev = published.revision ∧ appPhase = .open`): atomically publish `PublishedView(cut', rev+1, current' = kept ∪ staged, .converged)`, reclassify staged records `.published`, reclassify displaced `toStop` records `.retiring` and transition ONLY `.open` ones to `.draining deadline`, and release `activeTx`.
     3. *Background Drain Outside Writer Lock:* Drive retiring records via `Drain.GateStep` + `ReleaseTicket` + `ConfirmCloseAndReleaseDeps` / `FailStop`.
   - **Branch B (`blockedStarts ≠ []` — Fenced, Phase-Preserving Exclusive Cutover):**
     1. *Pre-withdrawal check:* If ANY `i ∈ blockerClosure` is already in `.quarantined`, `.stopFailed _`, or `.stopUnknown`, release `activeTx` immediately and return **Pre-Withdrawal Rejection** (zero withdrawal occurred; `published` unchanged; faulted phases preserved!).
     2. *Withdraw affected closure (`ExclusiveWithdraw`, fenced by `activeTx.expectedRev = published.revision ∧ appPhase = .open`):* Atomically publish `PublishedView(cut_current, rev+1, current_kept, .transitioning txId unavailableIds)` AND **atomically advance `activeTx.expectedRev := rev + 1`**, reclassifying withdrawn `toStop ∪ blockerClosure` records from `.published` to `.retiring` and transitioning ONLY `.open` gates to `.draining deadline` (preserving existing `.draining`/`.stopping` phases!).
     3. *Drain & confirm `blockerClosure`:* Drive `blockerClosure` (dependents first via `depLeases`) until all `directBlockers` execute `ConfirmCloseAndReleaseDeps`, checking for `CloseApp` preemption across waits. If ANY blocker hits `.quarantined`, `.stopFailed`, `.stopUnknown`, or `CloseApp` preempts: publish `.degraded txId unavailableIds reason` (advancing `rev` and releasing `activeTx` — handing off cleanly to `CloseApp` if preempted!) with zero exclusive starts.
     4. *Start `toStart` in `topoSortStart` order:* Run the exact `ReserveInst → BindDep → AcquireTicket → StageReady` loop (using the updated `activeTx.expectedRev`). On failure, run the exact failing-attempt + reverse-order staged drain/stop sweep and publish `.degraded` (never restoring a closed handle!).
     5. *Publish converged view (`PublishExclusive`, fenced by `activeTx.expectedRev = published.revision ∧ appPhase = .open`):* Atomically publish `PublishedView(cut', rev+2, current', .converged)`, reclassify staged records `.published`, release `activeTx`, and drain any remaining non-blocker `toStop` outside the writer lock.

### 3.2 Formal Invariant (`ReconcileWF st`)

All eight clauses hold inductively across **every** single small step:
1. **Unique keys & ID coherence:** `current` has distinct `ResId`s; `store` has distinct keys; `∀ (k, rec) ∈ st.store, k = rec.inst ∧ rec.gate.incarnation = rec.inst ∧ k < st.nextInst`.
2. **Exact published correspondence:** `(id, i) ∈ st.current ↔ ∃ rec, lookup st.store i = some rec ∧ rec.id = id ∧ rec.origin = .published`, and every published record has `rec.gate.phase = .open`.
3. **Complete dependency capture & pin match:** `(rec.depInsts.map Prod.fst).Nodup`; for every non-closed, non-aborted, non-`acquiring` record, `dom(rec.depInsts) = rec.spec.depSet` (for `acquiring`, `⊆`); every `(d, i_d) ∈ rec.depInsts` while non-closed/non-aborted points to a non-closed/non-aborted `depRec` with `depRec.id = d ∧ rec.inst ∈ depRec.gate.depLeases` (and if `.published`, `current[d] = some i_d`).
4. **Inverse pin provenance:** Every `ownerInst ∈ rec.gate.depLeases` points to a non-closed, non-aborted `ownerRec` in `store` with `(rec.id, rec.inst) ∈ ownerRec.depInsts`.
5. **Store dependency acyclicity:** `FiniteOrder.Acyclic (StoreDepEdge st.store)`.
6. **Unconditional Exclusivity Invariant:** No two distinct non-closed, non-aborted records in `store` share the same `some conflictKey`.
7. **Per-ticket freshness, uniqueness, & ownership:** `ticketLedger` has distinct keys `< nextTicket`; `tid ∈ store[inst].tickets ↔ ticketLedger[tid].owner = inst ∧ ticketLedger[tid].state ≠ .confirmedReleased`; and `rec.gate.phase ∈ {.closed, .abortedNoAlloc} → rec.tickets = []`.
8. **Gate invariant:** Every `rec ∈ st.store` satisfies `CordisHost.Drain.GateWF rec.gate`.

### 3.3 Algebraic Laws (Proof Obligations in `CordisHost.Reconcile`)

1. **Oriented Topological Sort Soundness** (`topoSortStart`, `topoSortStop` on acyclic `Nodup` subsets with external dependencies in `toKeep`).
2. **Exact Plan Partition & Kept-Dependency Closure** (`toKeep`/`toStop` partition `dom(current)`; `toKeep`/`toStart` partition `dom(D)`).
3. **Transaction-Local Zero-Churn:** When `currentSpecs(st) ≈ D`, `affected = []`, `toStop = []`, `toStart = []`, transaction executes `0` starts and `0` new drains, preserving `st.current` and every published `InstId` identically.
4. **Inductive Preservation of `ReconcileWF`:** Every small step—including `ReleaseTicket`, `ConfirmCloseAndReleaseDeps`, `AbortUnusedAndReleaseDeps`, `ExclusiveWithdraw`, and `BeginCloseWithdraw`—preserves all 8 clauses of `ReconcileWF`.
5. **Six Exact Outcome Contracts:**
   - *(1) Validation / Branch B Pre-Withdrawal Rejection:* Under enforced `maxWiring` (containing no write-to-published-payload primitives), pure wiring callbacks, and no trusted-admin override, the rejecting transaction leaves `published`, `store`, `ticketLedger`, `nextInst`, and `nextTicket` unchanged and performs zero writes to published payloads.
   - *(2) Branch A Success:* At the publication instant, `ReconcileWF st'`, `currentSpecs(st') ≈ D`, kept IDs retain `InstId`s, new IDs are fresh, and `.open` entries in `toStop` become `.retiring` / `.draining`.
   - *(3) Branch A Prepare Abort:* `published` unchanged by this transaction; zero writes by this transaction to previously published payloads (under enforced `maxWiring` + adapter prepare-isolation); `nextInst` and `nextTicket` advance monotonically; failing attempt and reversed staged sweep conserved in `store`/`ticketLedger`.
   - *(4) Branch B Success:* Converged view published after confirmed blocker closure, preserving Exclusivity throughout.
   - *(5) Branch B Post-Withdrawal Degraded Abort:* Publishes `.degraded` (never restoring a closed handle); Unconditional Exclusivity and Ticket Conservation hold.
   - *(6) Post-Publication Retirement Fault:* The faulting retirement transition itself leaves `published` unchanged; the displaced incarnation retains its unconfirmed tickets, fault state, and outgoing `depLeases` in `store`. Faults known at `FinishClose` appear in the immutable `closeSummary`, while any fault occurring after `FinishClose` under the retained background retirement manager is observable via `(:inspect-resources app)` / `(:faults app)`.
6. **Per-Ticket Conservation Safety (vs. Conditional Liveness):** At every reachable small step, every `tid < nextTicket` has a unique `owner : InstId` and exact disposition, and no ticket vanishes without `.confirmedReleased`. *(Unused reservations reaching `.abortedNoAlloc` is a separate conditional liveness theorem assuming normal coordinator completion.)*
7. **Dependency-Safe Failure Sweep, Multi-Commit Retirement Preservation, & Independent-Domain Confluence.**

---

## 4. Algebra 4 — Two-Component Capability & Purity Product Lattice (`CordisHost.Capability`)

### 4.1 Natural-Language Specification

A policy is a pair `(maxWiring, maxLatent)` in the bounded distributive product lattice `CapSet × CapSet`:
- `maxWiring` bounds effects during plugin evaluation AND the **immediate call effects** of any host-invoked wiring callback (`:install`, `:accepts?`, `:transform`, including slot replay) — containing NO write-to-published-payload primitives under enforced presets!
- `maxLatent` bounds effects of runtime handler closures returned by the descriptor (including runtime handlers returned by pure wiring callbacks).

| Policy Preset | `maxWiring` (Load & Immediate Wiring Calls) | `maxLatent` (Returned Runtime Handler Bodies) | Intended Use |
| --- | --- | --- | --- |
| `:pure-data` ($\bot$) | $\emptyset$ | $\emptyset$ | Strict `PushbackReader` EDN reader with fresh private `Object` EOF sentinel, double-read EOF check, recursive `pure-edn-val?`, zero compiler eval |
| `:pure-wiring` | `{evalCode}` | `{evalCode}` | Pure Clojure functions & descriptors over allowlisted pure namespaces |
| `:managed-resources` | `{evalCode, managedResources}` | `{evalCode, managedResources}` | Pure wiring + declarative `:resources` & `current-resource` references |
| `:host-managed` | `{evalCode, managedResources}` | `{evalCode, managedResources, runtimeIO, javaInterop, rawThreads}` | Target policy for **all 9 migrated `llm/` & `rodeo/` plugins**: strictly pure wiring (zero top-level I/O, `Duration`, `io/file`, `LinkOption`, `System/getenv`, reflection, or `atom`s), while runtime handlers may do I/O and JDK interop; `globalRegistry`, `ambientState`, and `dynamicEval` are forbidden everywhere! |
| `:unrestricted` ($\top$) | All caps | All caps | Backwards-compatible default for legacy callers |

### 4.2 Formal Definition & Residual-Fuel Step-Indexed Logical Relation (`CordisHost.Capability`)

- **Atomic capabilities:** `Cap := evalCode | managedResources | runtimeIO | javaInterop | rawThreads | ambientState | globalRegistry | dynamicEval`.
- **Two-component callable signature:** Every callable carries `(callCaps : CapSet, retLatentCaps : CapSet)`.
- **Restricted Core Language (`CoreExpr`):** `lit`, `coll`, `quoted`, `var` (lexical `Env` first, then closed primitive table), `letBind`, `lam` (with explicit parameter `(callCaps, retLatentCaps)` contracts; unknown higher-order calls conservatively require `⊤`), `app`, `prim` (where `current-resource` at wiring time returns an inert reference requiring `{managedResources}` only), and `unsupported` (assigned `(⊤, ⊤)`).
- **Residual-Fuel Total Prefix-Tracing Semantics (`evalCore`):**
  `evalCore : Nat → ValEnv → CoreExpr → Outcome (Val × Nat) × CapSet` where `Outcome α := ok α | err Err | outOfFuel`.
  - Every closure application decrements remaining fuel by `1` (`0` fuel immediately returns `(.outOfFuel, ∅)`), and every `.ok (v, rem)` satisfies `rem ≤ fuel` (with strict `rem < fuel` whenever a closure call occurred!).
  - Every outcome (`.ok`, `.err`, `.outOfFuel`) returns the exact `CapSet` of primitive effects executed on its prefix.
- **Step-Indexed Logical Relation (`ValSatisfies`, terminating in Lean 4 via `termination_by (k, sizeOf v)`!):**
  ```
  ValSatisfies 0 _ _ _ := True
  ValSatisfies (k + 1) _ _ (.scalar _) := True
  ValSatisfies (k + 1) callB retB (.coll vs) :=
    ∀ v ∈ vs, ValSatisfies (k + 1) callB retB v
  ValSatisfies (k + 1) callB retB (.clos env paramSigs body) :=
    ∀ j ≤ k, ∀ args,
      (∀ i, ValSatisfies j (paramSigs i).1 (paramSigs i).2 (args i)) →
      let (out, caps) := evalCore j (extend env args) body
      caps ⊑ callB ∧ (∀ v' rem, out = .ok (v', rem) → rem ≤ j ∧ ValSatisfies rem retB retB v')
  ```
  With downward closure `ValSatisfies_mono : m ≤ n → ValSatisfies n c r v → ValSatisfies m c r v`, evaluating `app f a` at fuel `j + 1` evaluates `f` at `j + 1` to `(clos, rem₁)` with `rem₁ ≤ j + 1`, evaluates `a` at `rem₁` to `(arg, rem₂)` with `rem₂ ≤ rem₁`, and if `rem₂ = 0` returns `(.outOfFuel, caps)` else spends `1` unit of fuel entering `clos`'s body at `bodyFuel := rem₂ - 1 < rem₁` (instantiating `ValSatisfies rem₁` at `bodyFuel < rem₁` via downward closure) yielding `(v', rem₃)` with `rem₃ ≤ bodyFuel` and **`ValSatisfies rem₃`**—with zero index mismatch!

### 4.3 Algebraic Laws (Proof Obligations in `CordisHost.Capability`)

1. **Bounded Distributive Product Lattice Laws** & **Strict Preset Chain** (`pureData ⊑ pureWiring ⊑ managedResources ⊑ hostManaged ⊑ unrestricted`).
2. **Policy Monotonicity:** `admits P₁ e = true ∧ P₁ ⊑ P₂ → admits P₂ e = true`.
3. **Inert Quote & Lexical Shadowing Exactness:** Quoted forms never trigger primitive capabilities; local `let`/`lam` bindings shadow globals accurately.
4. **Total Prefix & Residual-Fuel Step-Indexed Semantic Soundness:**
   If `admits (maxWiring, maxLatent) Γ e = true` and `EnvSatisfies k Γ env`, then for every `j ≤ k`, letting `(out, execCaps) := evalCore j env e`:
   - `execCaps ⊑ maxWiring` holds unconditionally across **all three** outcomes (`.ok`, `.err`, `.outOfFuel`), AND
   - if `out = .ok (v, rem)`, then `rem ≤ j` AND `ValSatisfies rem maxLatent maxLatent v` (and any wiring callback `:install` / `:accepts?` / `:transform` satisfies `ValSatisfies rem maxWiring maxLatent`).
5. **Ambient-Global & Side-Channel Rejection** under every `P ⊑ hostManaged`, and **Pure-Data Soundness** under `pureData`.

### 4.4 Clojure Reader, Unforgeable `IdentityHashMap` Issuance, & Evaluator Trust Boundary

- **Safe `:pure-data` EDN reader:** Uses `java.io.PushbackReader`, a fresh private `(Object.)` EOF sentinel compared via `identical?`, `{:readers {} :eof eof-sentinel}`, asserts `(not (identical? first-val eof-sentinel))` AND `(identical? second-val eof-sentinel)`, and recursively validates `pure-edn-val?` (whitelist: `nil`, booleans, numbers, strings, keywords, plain persistent vectors/sets/hash-maps—rejecting `#inst`, `#uuid`, symbols, lists, and `Sorted` maps), never touching `clojure.lang.Compiler`.
- **Code-mode pre-read syntax scan + single-read verification:** Because Clojure's `read` expands syntax-quote (`` ` ``) into `clojure.core/seq`/`concat` forms before returning, code-mode checking under enforced policies runs a **Clojure-aware raw source pre-scan** (properly tracking string literals with backslash escapes, `;` line comments, and `\c` / `\newline` / `\uXXXX` character literals so e.g. `` \` ``, `\"`, or `\;` are handled accurately!) that rejects unquoted backtick `` ` ``, `#=`, and unallowlisted `#tag` reader macros **before** parsing exact source bytes once with `*read-eval* false`, then runs the closed-world lexical form analyzer `cordis.capability/check-forms!` over those exact parsed forms and passes those exact forms to the evaluator.
- **Unforgeable Host-Issued Artifact Registry (Synchronized Private `IdentityHashMap`):**
  - Each `cordis/application` owns a synchronized private `java.util.IdentityHashMap` (`issued-artifacts`, inaccessible outside the application closure; `WeakHashMap` is NOT used because it relies on `.equals`).
  - `load-plugin` / `define-plugin!` allocates a fresh opaque token `(Object.)`, stores `{:descriptor exact-immutable-map :source-digest sha256 :policy p :evaluator-id eid :analyzer-version v}` under that token by object identity in `issued-artifacts`, and returns the token (or a record referencing the token whose stored descriptor is ALWAYS fetched from `issued-artifacts`, never trusting any caller-supplied copy!).
  - Cache key is `[id file source-digest policy evaluator-id analyzer-version]`.
  - Under enforced policies (`policy ≠ :unrestricted`), `attach!`, `register-entrypoint` (predicates), installer-produced declarations, memory definitions, and `plugin-checkpoint` restore look up the token by identity in `issued-artifacts`, retrieve the **host-stored descriptor**, and verify `issued.policy ⊑ targetPolicy ∧ issued.evaluatorId = targetEvaluatorId` (rejecting copied tokens paired with altered descriptors, forged `deftype`s, or raw maps unless an explicit trusted host-admin override hypothesis is enabled).
- **Explicit Evaluator Trust Boundary:** Lean proves semantic effect soundness for `evalCore`; `:pure-data` is unconditionally sound; optional `:sci` (`cordis.sci-evaluator` under opt-in `:sci` alias) enforces runtime capability bindings; and the zero-dep static gate assumes standard Clojure core semantics for allowlisted pure forms rather than proving JVM bytecode refinement.

---

## 5. Host Refinement Transition System (`CordisHost.HostRefinement`)

### 5.1 Small-Step Host State & Transitions

```
AppPhase   := open | settling | closing | closed

ViewStatus := converged
            | transitioning (txId : Nat) (unavailable : List ResId)
            | degraded (txId : Nat) (unavailable : List ResId) (reason : Err)
            | closing
            | closed (summary : CloseSummary)

PublishedView := {
  cut      : KernelCut,
  revision : Nat,
  current  : List (ResId × InstId),
  status   : ViewStatus
}

RequestPin := {
  pinId       : Nat,
  revision    : Nat,
  refCount    : Nat,   -- > 0 while live; cloned for async children
  pinnedView  : PublishedView,
  pinnedInsts : List (ResId × InstId × ExtLeaseId)
}

ActiveTx := {
  txId            : Nat,
  expectedRev     : Nat,                     -- advanced atomically on ExclusiveWithdraw!
  kind            : overlap | exclusive | close,
  settlementToken : Option SettlementToken   -- some t ↔ kind = .close
}

HostState := {
  published    : PublishedView,
  store        : List (InstId × IncarnationRecord),
  ticketLedger : List (TicketId × TicketRecord),
  requests     : List RequestPin,
  activeTx     : Option ActiveTx,
  closeSummary : Option CloseSummary,
  nextInst     : Nat,
  nextTicket   : Nat,
  nextTx       : Nat,
  nextPin      : Nat,
  appPhase     : AppPhase,
  policy       : Policy
}
```

- **Small-Step Transitions (`HostStep`):**
  1. `AdmitRequest(reqIds)`, `ClonePin(pinId)`, `ReleasePin(pinId)`: Atomically checks `appPhase = .open`, `∀ id ∈ reqIds, id ∈ dom(published.current) ∧ id ∉ unavailable(published.status)`, acquires `extLease` on every `published.current[id]` (all-or-nothing rollback on failure), and creates `RequestPin` with `refCount = 1`. Inside a pinned request, all `entrypoint-value` / `current-lookup` calls read `pinnedView.cut`, and every `with-resource id` requires `id ∈ dom(pin.pinnedInsts) ∧ pin.refCount > 0` (or, for an unpinned top-level call, executes a fresh single-ID `AdmitRequest`). Async children acquire a ref-counted clone via `ClonePin` (enabled only while `refCount > 0`) and decrement via `ReleasePin` in `finally`; underlying `extLeases` release only when `refCount` reaches `0` (and self-pin deadlock detection checks logical `pinId`!).
  2. `ProbeOrValidate`: Executes tentative `cordis.core` steps (with explicit program & draw witnesses); leaves `published`, `store`, `ticketLedger`, `requests`, `nextInst`, `nextTicket` literally unchanged.
  3. `BeginTx` / `ReserveInst` / `BindDep` / `AcquireTicket` / `StageReady` / `AbortUnusedAndReleaseDeps` / `PublishOverlap`.
  4. `ExclusiveWithdraw` (stutters on `published.cut`, advances `published.revision` AND `activeTx.expectedRev` together, reclassifies withdrawn `.published` records to `.retiring`, transitions only `.open` gates to `.draining`), `ExclusiveDegrade`, `PublishExclusive`.
  5. `BackgroundDrainStep` / `ReleaseTicket` / `ConfirmCloseAndReleaseDeps` / `ResolveFaultAndReleaseDeps` / `FailStop`.
  6. `CloseApp` (single-owner, race-free, idempotent 4-step shutdown):
     - **Step 1 (`BeginSettling` & `SettlementCommit`):** Single close owner acquires `activeTx` (`kind = .close`, with a unique `settlementToken`; signaling preemption to any waiting exclusive writer and waiting for its `.degraded` handoff; concurrent `close!` callers wait on the shared close promise) and atomically flips `appPhase : open → settling`—immediately closing all ordinary request admissions and ordinary commits. Only the close owner's `settlementToken` may execute **`SettlementCommit(token)`** (an explicit host transition enabled iff `appPhase = .settling ∧ activeTx.settlementToken = token`, allowing pre-close settlement hooks such as `llm/gui-modifier` preview rollback via `restore!` to publish a valid `cordis.core` checkpoint restore with its full kernel simulation witness under the close owner's existing `activeTx`!). If any settlement hook throws, `CloseApp` records the error in `closeSummary.settlementErrors` and **unconditionally proceeds** to Step 2 so `appPhase` never stalls and the shared close promise always resolves.
     - **Step 2 (`BeginCloseWithdraw` — single atomic transition preserving `ReconcileWF` Clause 2!):** Atomically flips `appPhase : settling → closing`, invalidates definition caches & checkpoints, clears `published.current := []`, sets `published.status := .closing`, reclassifies **every** `.published` record in `store` to `origin = .retiring`, and transitions ONLY `.open` gates to `.draining deadline` (preserving already-retiring/faulted phases verbatim!).
     - **Step 3 (`DriveCloseDrain`):** Drives retiring records up to `close-timeout-ms` (reporting any still-`.stopping` records in `:stopping-in-progress`).
     - **Step 4 (`FinishClose`):** Atomically flips `appPhase := .closed`, stores the immutable first `closeSummary` (capturing facts known at `FinishClose`, including `:settlement-errors`, `:closed`, `:quarantined`, `:stopping-in-progress`, and `:faults`), releases `activeTx`, and retains the background retirement manager for late straggler releases & stop acknowledgments (any fault arising *after* `FinishClose` is observable via `(:inspect-resources app)` / `(:faults app)` rather than mutating `closeSummary`). All concurrent and repeated `close!` calls return the exact stored `closeSummary` idempotently. *(JVM generation namespaces kept for live closures remain explicitly outside `close!`'s physical teardown set.)*

### 5.2 Refinement Theorems (Proof Obligations in `CordisHost.HostRefinement`)

1. **Kernel Simulation Witness:** Every `HostStep` either stutters on `published.cut` (including `ExclusiveWithdraw`, `BeginSettling`, `BeginCloseWithdraw`, `AdmitRequest`, `BackgroundDrainStep`, `PrepareAbort`) or simulates a finite valid sequence of `cordis.core/step` transitions (including `PublishOverlap`, `PublishExclusive`, and `SettlementCommit`) with explicit host program & draw witnesses—requiring **zero modifications** to `impl/core/src/cordis/core.clj`.
2. **Candidate Purity:** `ProbeOrValidate` leaves `published`, `store`, `ticketLedger`, `requests`, `nextInst`, and `nextTicket` literally unchanged.
3. **Linearized Publication & Admission Safety:**
   - *Admission instant:* No request is ever admitted after `appPhase ≠ .open`, nor for any resource `id` marked unavailable/withdrawn in `published.status` at the admission instant.
   - *Post-admission use:* Every admitted `RequestPin` observes one consistent `PublishedView`, and subsequent `with-resource id` calls while `pin.refCount > 0` resolve to the exact admitted incarnation `pin.pinnedInsts[id]`—which graceful draining keeps physically open until `refCount` reaches `0` under `quarantine` (and until forced timeout under `forceDestroy`).
4. **Six Exact Outcome & Ticket Conservation Theorems** matching §3.3.5–§3.3.6 with explicit policy/isolation/no-override hypotheses.
5. **Physical Stop Guard:** No `HostStep` ever claims `Stopping` on incarnation `i` unless (a) `i ∉ range(published.current)`, (b) `i.gate.depLeases = []`, and (c) either `i.gate.extLeases = []` or (`i.gate.timeoutPolicy = .forceDestroy ∧ now ≥ deadline`); and no outgoing `depLeases` are released except atomically via (i) `AbortUnusedAndReleaseDeps` (`rec.tickets = []`), (ii) `ConfirmCloseAndReleaseDeps` (`rec.tickets = [] ∧ adapterConfirmed`), or (iii) `ResolveFaultAndReleaseDeps` (`rec.tickets = [] ∧ StopEvidence`, i.e., retried `adapterConfirmed` or explicit `operatorForceAck`).

### 5.3 Trace-Level Differential Conformance Contract

`proofs/bindings/host/check` will extend `CordisHostCheck` and `host_conformance.clj` to compare **full small-step event traces, incarnation IDs, ticket ledgers, lease pins, and fault records** across:
- Disjoint-slot collision, `nil`-value presence, `sorted-map` rejection, `.invalidEntry`-before-`.keyConflict` precedence, canonical `keyLt` ordering, exact `projectToSlotResult` agreement (`.err .failed`), and indexed rank-permutation invariance.
- Quiescence-aware inflationary cascade closure (`R → dormant H → A ← B`).
- `ReconcileWF` missing-pin, atomic `ReleaseTicket`, atomic `ConfirmCloseAndReleaseDeps` / `AbortUnusedAndReleaseDeps`, and one-resource `CloseApp` (`BeginCloseWithdraw` origin reclassification!).
- Installing the **first** exclusive resource into an empty store, mixed batches, Branch B `expectedRev` advance across withdrawal, already-`.stopUnknown` pre-withdrawal rejection, and multi-handle reload through reconciliation.
- Multi-commit during drain, partial start failure + failing-attempt cleanup + reverse staged drain/stop sweep + dependent-pin blocking on rollback stop failure, and post-publication stop failure.
- Admission vs. `BeginSettling`/`BeginCloseWithdraw` race, ref-counted `ClonePin`/`ReleasePin`, reentrant cross-thread `pinId` self-pin rejection, and `triggerTimeout(forceDestroy) → releaseExt` inside `.stopping true`.
- Lexical shadowing, inert quotes, residual-fuel error/OOF prefix effect bounds, raw pre-read backtick rejection, double-read private-`Object` EDN EOF check, and private `IdentityHashMap` `CheckedPlugin` unforgeability.

---

## 6. Migration Obligations for All 9 Stateful Plugins

> **Current baseline:** Zero of the 9 plugins currently pass `:host-managed`. Below are the exact wiring and lifetime obligations to migrate all 9 plugins to `:host-managed` with zero `current-plugin-state` calls, zero top-level mutable atoms, and zero wiring-time Java interop / env / filesystem / reflection calls:

| Plugin | Declared `:resources` & Mode | Concrete Wiring & Lifetime Migration Obligations |
| --- | --- | --- |
| `llm/attachments` | `:llm.attachments/state` (`:state-cell`, `:overlap :exclusive`, conflictKey `[:llm.attachments/quota]`) | Move top-level `no-links` `LinkOption` array out of wiring; hold ref-counted quota lease through the actual final byte-charge release—including deferred `after-commit!` release AND transaction abort/failure cleanup (`after-rollback`/`finally`). |
| `llm/authoring` | `:llm.authoring/state` (`:state-cell`, `:overlap :exclusive`, conflictKey `[:llm.authoring/lock]`) | Move top-level `no-links` `LinkOption` array (line 24) and `System/getenv` (`resolved-policy`) out of wiring (host-injected config); replace raw exported `:mutation-lock` atom with a scoped `with-authoring-lock` operation; route authored plugin callbacks through the private `IdentityHashMap`-verified `CheckedPlugin` ingress. |
| `llm/events` | `:llm.events/bus` (`:state-cell`, `:overlap :overlap-allowed`) | Zero churn preserves subscribers on unchanged spec; route `unsubscribe!` to the originating bus incarnation; hold ref-counted leases during fanout and deferred post-commit delivery (with `after-rollback`/`finally` release on tx abort); emit an explicit terminal `{:type :bus-closed}` event to live subscribers when an old bus clears on replacement or detach. |
| `llm/gui-modifier` | `:llm.gui-modifier/state` (`:state-cell`), `:llm.gui-modifier/scheduler` (`:scheduler`, `:depends-on [:llm.gui-modifier/state]`) | Remove cached authoring lock—use authoring's scoped `with-authoring-lock`; linearize preview creation/replacement with `BeginSettling` on the host's admission/phase lock (checking `appPhase = .open` atomically when publishing the preview modification and recording `:active-preview` only while `appPhase = .open`, so an already-admitted caller cannot open or overwrite `:active-preview` once `BeginSettling` flips `appPhase : open → settling`); register a pre-close settlement hook authorized by `activeTx.settlementToken` to roll back via `SettlementCommit(token)` and clear `:active-preview` to `nil` (before `BeginCloseWithdraw` invalidates checkpoints); schedule auto-rollback via `schedule-once-leased!`. |
| `llm/runs` | `:llm.runs/supervisor` (`:state-cell`, `:overlap :exclusive`, conflictKey `[:llm.runs/fencing]`), `:llm.runs/executor` (`:executor`, `:depends-on [:llm.runs/supervisor]`), `:llm.runs/cancel-scheduler` (`:scheduler`, `:depends-on [:llm.runs/supervisor :llm.runs/executor]`) | Submit runs via `submit-leased!` and cancellation watcher via `schedule-periodic-leased!`; when a watcher tick dispatches an executor job, clone the required SQL + supervisor pin via `ClonePin` into the dispatched job through its exit; cancel/join scheduler before draining executor; persist monotonic fencing epoch in durable/host state across actual supervisor replacement. |
| `llm/subagents` | `:llm.subagents/state` (`:state-cell`, `:overlap :exclusive`, conflictKey `[:llm.subagents/trees]`), `:llm.subagents/executor` (`:executor`, `:depends-on [:llm.subagents/state]`) | Exclusive state key forces Branch B drain before state replacement; every active tree and submitted job retains a ref-counted `ClonePin` on `:llm.subagents/state`, `:llm.subagents/executor`, `:harness/runs`, and SQL through completion. |
| `llm/provider/openai` | `:llm.openai/http-client` (`:http-client`), `:llm.openai/timeout-scheduler` (`:scheduler`), `:llm.openai/recent-modalities` (`:state-cell`, `:init nil`) | Replace top-level `Duration` calls with plain integer millisecond literals; migrate both `current-plugin-state` and top-level `(atom nil)` `recent-modalities`; hold client + watchdog leases through response-body close/cancellation; run the self-rescheduling watchdog under one linearized periodic registration; **deterministic JDK policy:** confirm `AutoCloseable.close()` on JDK 21+, and deterministically **reject `:http-client` start on JDK < 21** with `{:reason :unsupported-jdk-http-client-close}`. |
| `llm/server-owner` | `:llm.server-owner/jvm-locks` (`:state-cell`, `:overlap :exclusive`, conflictKey `[:llm.server-owner/jvm-locks]`) | Move top-level `no-links` `LinkOption` array (line 24), reflective closeability check (line 162), path resolution (`io/file`), delayed probe client, and JVM shutdown-hook registration into a trusted host service/adapter; share the JVM-wide `ConflictArbiter` across participating applications for JVM-global lock exclusion; pin services used by the long-running server. |
| `rodeo/thread-search` | `:rodeo.thread-search/workers` (`:process-table`, `:overlap :exclusive`, conflictKey `[:rodeo.thread-search/workers]`, `:timeout-policy :force-destroy`) | Inject plugin directory (`here`) via host config (zero top-level `io/file` interop); track each dynamic worker child from process creation (including partial startup failure), preserve identity fencing (`identical?`), confirm process exit + pending-queue failure + reader-thread join before releasing cleanup authority; enforce **per-store worker arbitration** inside `:process-table` (confirming old store worker exit before launching replacement, sharing arbiter across applications when cross-app exclusivity is required). |
