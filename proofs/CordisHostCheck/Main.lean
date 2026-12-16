import CordisHost
import Lean.Data.Json
import Lean.Elab.Deriving.FromToJson

/-!
Executable JSON-lines differential conformance oracle for `CordisHost`.

Reads one JSON request per stdin line, executes the verified decidable functions in
`CordisHost.{Program, Slot, Compiler, Probe, Lifecycle, Separation, Drain, Reconcile}`,
and writes one JSON response line to stdout so `proofs/bindings/host/check` can compare
Clojure `cordis.{registry,resources}` directly against the Lean models in CI.
-/
namespace CordisHostCheck

open Lean CordisHost.Program CordisHost.Slot CordisHost.Compiler CordisHost.Probe CordisHost.Lifecycle
open CordisHost.Separation CordisHost.Drain CordisHost.Reconcile

structure StageEntryReq where
  label : String
  next : Option String := none
  childEntry : Option String := none
  deriving FromJson

structure SlotOpReq where
  kind : String
  id : String
  order : Nat := 0
  childIndex : Int := -1
  tx : String := "id"
  hasRewrite : Bool := false
  rewritePred : Option String := none
  deriving FromJson

structure ProbeNodeReq where
  reqs : List String
  provs : List String
  targets : List String
  order : Nat
  childIndex : Int
  deriving FromJson

structure InstallerReq where
  reqs : List String
  oldOwned : List String
  deriving FromJson

structure ChildSpecReq where
  requires : List String := []
  provides : List String := []
  extendsKeys : List String := []
  hasProvides : Bool := false
  hasExtends : Bool := false
  deriving FromJson

structure PluginSpecReq where
  hasTarget : Bool := false
  target : Option String := none
  hasTransform : Bool := false
  transformValid : Bool := true
  replaceAcceptsValid : Bool := true
  hasInstall : Bool := false
  installValid : Bool := true
  hasProvides : Bool := false
  hasExtends : Bool := false
  hasChildren : Bool := false
  childrenValid : Bool := true
  fieldsValid : Bool := true
  requires : List String := []
  provides : List String := []
  extendsKeys : List String := []
  children : List ChildSpecReq := []
  deriving FromJson

structure HandleReq where
  id : String
  owned : List String := []
  installed : List String := []
  targets : List String := []
  requires : List String := []
  active : Bool := true
  legacy : Bool := false
  deriving FromJson

structure ActiveSlotReq where
  key : String
  base : Int
  pred : String
  unmodifiable : Bool := false
  allowRewrite : Bool := false
  ops : List SlotOpReq := []
  deriving FromJson

-- ---- New Algebra Request Types ----

structure KVEntryReq where
  key : String
  value : Option String := none
  deriving FromJson

structure DisjointLayerReq where
  id : String
  order : Option Nat := none
  childIndex : Option Int := none
  isUnique : Option Bool := none
  entries : Option (List KVEntryReq) := none
  deriving FromJson

structure DrainStepReq where
  op : String
  inc : Option Nat := none
  seq : Option Nat := none
  depInst : Option Nat := none
  deadline : Option Nat := none
  now : Option Nat := none
  outcome : Option String := none
  err : Option String := none
  evidence : Option String := none
  deriving FromJson

structure EffectiveSpecReq where
  id : String
  owner : Option String := none
  adapter : Option String := none
  adapterVersion : Option Nat := none
  callbackVersion : Option Nat := none
  config : Option String := none
  depSet : Option (List String) := none
  overlap : Option String := none
  conflictKey : Option String := none
  timeoutPolicy : Option String := none
  deriving FromJson

structure CurrentPairReq where
  id : String
  inst : Nat
  deriving FromJson

structure ReconcileStepReq where
  op : String
  id : Option String := none
  spec : Option EffectiveSpecReq := none
  desired : Option (List EffectiveSpecReq) := none
  inst : Option Nat := none
  dep : Option String := none
  depInst : Option Nat := none
  tid : Option Nat := none
  ticketOutcome : Option String := none
  err : Option String := none
  deadline : Option Nat := none
  newCurrent : Option (List CurrentPairReq) := none
  keptIds : Option (List String) := none
  confirmed : Option Bool := none
  evidence : Option String := none
  gateAction : Option String := none
  seq : Option Nat := none
  now : Option Nat := none
  deriving FromJson

structure ReconcileReq where
  steps : List ReconcileStepReq
  deriving FromJson

inductive Request where
  | reachable (prog : List StageEntryReq) (seeds : List String)
  | slot (base : Int) (pred : String) (unmodifiable : Bool) (allowRewrite : Bool) (ops : List SlotOpReq)
  | probe (allNodes : List ProbeNodeReq) (activeInProbe : List String) (supplied : List String)
          (externalReserved : List String) (completedOmitted : List String) (remaining : List InstallerReq)
  | checkSlotErrors (allNodes : List ProbeNodeReq) (activeInProbe : List String) (supplied : List String)
          (externalReserved : List String) (completedOmitted : List String) (remaining : List InstallerReq)
          (activeSlots : List ActiveSlotReq)
  | childCycles (plugin : PluginSpecReq) (hasOverride : Bool := false) (override : Option String := none)
  | compileStages (plugin : PluginSpecReq) (hasOverride : Bool := false) (override : Option String := none)
                  (installed : List String := [])
  | cascade (handles : List HandleReq) (root : String) (cascade : Bool)
  | separation (target : Option String := none) (entryPred : Option String := none)
               (base : Option (List KVEntryReq) := none) (layers : List DisjointLayerReq)
  | drain (inc : Option Nat := none) (timeoutPolicy : Option String := none) (steps : List DrainStepReq)
  | reconcile : ReconcileReq → Request
  deriving FromJson

private def interpPred : String → (Int → Bool)
  | "pos" => fun x => x > 0
  | "nonneg" => fun x => x >= 0
  | _ => fun _ => true

private def interpTx : String → (Int → Option Int)
  | "inc" => fun x => some (x + 1)
  | "dec" => fun x => some (x - 1)
  | "mul2" => fun x => some (x * 2)
  | "zero" => fun _ => some 0
  | "fail" => fun _ => none
  | _ => fun x => some x

private def rankToJson (r : Rank) : Json :=
  Json.arr #[toJson r.1, toJson r.2]

private def optRankToJson : Option Rank → Json
  | none => Json.null
  | some r => rankToJson r

private def errKindToString : LayerError → String
  | .unmodifiable => "unmodifiable"
  | .constraintRewriteDisabled => "constraintRewriteDisabled"
  | .rejected => "rejected"
  | .failed => "failed"

private def mkLayer (op : SlotOpReq) : Layer String Int :=
  let rewrite := if op.hasRewrite then some (op.rewritePred.map interpPred) else none
  { id := op.id, rank := (op.order, op.childIndex), transform := interpTx op.tx, replaceAccepts := rewrite }

private def isSlotEager (s : Slot String Int) : Bool :=
  match s.cache with
  | .eager _ => true
  | .delayed => false

private def applySlotOps (s : Slot String Int) (trace : List Bool) (eagerApplies : Nat) :
    List SlotOpReq → Except (LayerError × Option Rank × List Bool × Nat) (Slot String Int × List Bool × Nat)
  | [] => .ok (s, trace.reverse, eagerApplies)
  | op :: rest =>
    if op.kind == "remove" then
      let s' := removeLayer s op.id
      applySlotOps s' (isSlotEager s' :: trace) eagerApplies rest
    else if op.kind == "force" then
      let s' := forceSlot s
      applySlotOps s' (isSlotEager s' :: trace) eagerApplies rest
    else
      if s.options.unmodifiable then
        .error (.unmodifiable, s.maxRank, trace.reverse, eagerApplies)
      else
        let (s', cost) := addLayerWithCost s (mkLayer op)
        applySlotOps s' (isSlotEager s' :: trace) (eagerApplies + cost) rest

private def runSlot (base : Int) (pred : String) (unmodifiable : Bool) (allowRewrite : Bool)
    (ops : List SlotOpReq) : Json :=
  let opts : Options Int :=
    { accepts := interpPred pred, unmodifiable := unmodifiable, allowConstraintRewrite := allowRewrite }
  if !opts.accepts base then
    Json.mkObj [("ok", toJson false), ("error", toJson (errKindToString .rejected)),
                ("errorRank", Json.null), ("maxRank", Json.null)]
  else
    let init : Slot String Int := makeSlot base opts
    match applySlotOps init [] 0 ops with
    | .error (k, mr, eagerTrace, eagerApplies) =>
      Json.mkObj [("ok", toJson false), ("error", toJson (errKindToString k)),
                  ("errorRank", Json.null), ("maxRank", optRankToJson mr),
                  ("eagerTrace", toJson eagerTrace),
                  ("eagerApplies", toJson eagerApplies)]
    | .ok (finalSlot, eagerTrace, eagerApplies) =>
      match slotResult finalSlot with
      | .ok v _ =>
        Json.mkObj [("ok", toJson true), ("value", toJson v),
                    ("maxRank", optRankToJson finalSlot.maxRank),
                    ("eagerTrace", toJson eagerTrace),
                    ("eagerApplies", toJson eagerApplies)]
      | .err k er =>
        Json.mkObj [("ok", toJson false), ("error", toJson (errKindToString k)),
                    ("errorRank", optRankToJson er),
                    ("maxRank", optRankToJson finalSlot.maxRank),
                    ("eagerTrace", toJson eagerTrace),
                    ("eagerApplies", toJson eagerApplies)]

private def buildRawSlot (req : ActiveSlotReq) : Slot String Int :=
  let opts : Options Int :=
    { accepts := interpPred req.pred, unmodifiable := req.unmodifiable, allowConstraintRewrite := req.allowRewrite }
  let init : Slot String Int :=
    if opts.accepts req.base then makeSlot req.base opts
    else { base := req.base, options := opts, layers := [], maxRank := none, cache := .delayed }
  req.ops.foldl (fun s op =>
    if op.kind == "remove" then removeLayer s op.id
    else if op.kind == "force" then forceSlot s
    else addLayer s (mkLayer op)) init

private def mkPrefix (allNodes : List ProbeNodeReq) (activeInProbe supplied externalReserved completedOmitted : List String)
    (remaining : List InstallerReq) : Prefix String :=
  let nodes : List (ProbeNode String) :=
    allNodes.map (fun n => ⟨n.reqs, n.provs, n.targets, (n.order, n.childIndex)⟩)
  let insts : List (Installer String) :=
    remaining.map (fun i => ⟨i.reqs, i.oldOwned⟩)
  ⟨nodes, activeInProbe, supplied, externalReserved, completedOmitted, insts⟩

private def hexVal (c : Char) : Nat :=
  if '0' ≤ c && c ≤ '9' then c.toNat - '0'.toNat
  else if 'a' ≤ c && c ≤ 'f' then c.toNat - 'a'.toNat + 10
  else if 'A' ≤ c && c ≤ 'F' then c.toNat - 'A'.toNat + 10
  else 0

private def decodeUtf16Units : List Char → List Nat
  | [] => []
  | '\\' :: 'u' :: h1 :: h2 :: h3 :: h4 :: rest =>
    let code := ((hexVal h1 * 16 + hexVal h2) * 16 + hexVal h3) * 16 + hexVal h4
    code :: decodeUtf16Units rest
  | c :: rest => c.toNat :: decodeUtf16Units rest

private def decodeEncodedKw (s : String) : Option (List Nat) × List Nat :=
  if s.startsWith "kw:" then
    (none, decodeUtf16Units (s.drop 3).toList)
  else if s.startsWith "ns:" then
    let body := s.drop 3
    let parts := body.splitOn ":"
    match parts with
    | lenStr :: _ =>
      let nsLen := lenStr.toNat?.getD 0
      let afterLen := body.drop (lenStr.length + 1)
      let nsEnc := afterLen.take nsLen
      let nmEnc := afterLen.drop (nsLen + 1)
      (some (decodeUtf16Units nsEnc.toList), decodeUtf16Units nmEnc.toList)
    | [] => (none, decodeUtf16Units s.toList)
  else
    (none, decodeUtf16Units s.toList)

private def listNatLt : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => if x < y then true else if y < x then false else listNatLt xs ys

private def kwLt (a b : String) : Bool :=
  let (nsa, nma) := decodeEncodedKw a
  let (nsb, nmb) := decodeEncodedKw b
  match nsa, nsb with
  | none, none => listNatLt nma nmb
  | none, some _ => true
  | some _, none => false
  | some x, some y => if x == y then listNatLt nma nmb else listNatLt x y

private def stageOpToString : StageOp String → String
  | .provide k => "provide:" ++ k
  | .operate t => "operate:" ++ t
  | .instantiateInstall k => "instantiateInstall:" ++ k
  | .instantiateDecl idx => "instantiateDecl:" ++ toString idx
  | .unit => "unit"

private def mkPluginSpec (plugin : PluginSpecReq) : PluginSpec String :=
  { hasTarget := plugin.hasTarget
    target := plugin.target
    hasTransform := plugin.hasTransform
    transformValid := plugin.transformValid
    replaceAcceptsValid := plugin.replaceAcceptsValid
    hasInstall := plugin.hasInstall
    installValid := plugin.installValid
    hasProvides := plugin.hasProvides
    hasExtends := plugin.hasExtends
    hasChildren := plugin.hasChildren
    childrenValid := plugin.childrenValid
    fieldsValid := plugin.fieldsValid
    requires := plugin.requires
    provides := plugin.provides
    extendsKeys := plugin.extendsKeys
    children := plugin.children.map (fun c => ⟨c.requires, c.provides, c.extendsKeys, c.hasProvides, c.hasExtends⟩) }

-- ---- 1. Separation Oracle ----

private def buildContribMap (entries : List KVEntryReq) : ContribMap String (Option String) :=
  entries.foldl (fun acc e =>
    let single : ContribMap String (Option String) := ⟨[(e.key, e.value)], .cons (by simp) .nil⟩
    match combine acc single with
    | some m => m
    | none => acc) CordisHost.Separation.empty

private def interpEntryPred : String → (String → Option String → Bool)
  | "nonNil" => fun _ v => v.isSome
  | "nonBad" => fun _ v => v != some "bad"
  | "nonEmptyKey" => fun k _ => !k.isEmpty
  | _ => fun _ _ => true

private def runSeparation (target entryPred : String) (base : List KVEntryReq)
    (layers : List DisjointLayerReq) : Json :=
  let baseMap := buildContribMap base
  let dlayers : List (DisjointLayer String String (Option String)) :=
    layers.map (fun l =>
      { id := l.id
        rank := (l.order.getD 0, l.childIndex.getD (-1))
        contrib := buildContribMap (l.entries.getD [])
        isUnique := l.isUnique.getD true })
  let pred := interpEntryPred entryPred
  let res := evalDisjointSlot target kwLt pred baseMap dlayers
  let projected := projectToSlotResult res
  let projJson : Json :=
    match projected with
    | .ok _ _ => Json.null
    | .err k er => Json.mkObj [("error", toJson (errKindToString k)), ("errorRank", optRankToJson er)]
  match res with
  | .ok m =>
    let sorted := sortEntriesBy kwLt m.entries
    let entriesJson := sorted.map (fun (k, v) =>
      Json.arr #[toJson k, match v with | some s => toJson s | none => Json.null])
    Json.mkObj [
      ("ok", toJson true),
      ("entries", Json.arr entriesJson.toArray),
      ("projectedSlotError", projJson)
    ]
  | .error e =>
    match e with
    | .disjointOpForbidden _ r =>
      Json.mkObj [("ok", toJson false), ("errorKind", toJson "disjointOpForbidden"),
                  ("errorRank", rankToJson r),
                  ("projectedSlotError", projJson)]
    | .invalidEntry _ k r =>
      Json.mkObj [("ok", toJson false), ("errorKind", toJson "invalidEntry"),
                  ("errorKey", toJson k), ("errorRank", rankToJson r),
                  ("projectedSlotError", projJson)]
    | .keyConflict _ k existing r =>
      Json.mkObj [("ok", toJson false), ("errorKind", toJson "keyConflict"),
                  ("existingLayer", match existing with | some s => toJson s | none => Json.null),
                  ("errorKey", toJson k), ("errorRank", rankToJson r),
                  ("projectedSlotError", projJson)]

-- ---- 2. Drain Oracle ----

private def parseTimeoutPolicy : String → TimeoutPolicy
  | "forceDestroy" => .forceDestroy
  | _ => .quarantine

private def parseStopEvidence : String → StopEvidence
  | "operatorForceAck" => .operatorForceAck
  | _ => .adapterConfirmed

private def phaseToJson : DrainPhase String → Json
  | .reserved => Json.mkObj [("tag", toJson "reserved")]
  | .abortedNoAlloc => Json.mkObj [("tag", toJson "abortedNoAlloc")]
  | .open => Json.mkObj [("tag", toJson "open")]
  | .draining dl => Json.mkObj [("tag", toJson "draining"), ("deadline", toJson dl)]
  | .stopping forced => Json.mkObj [("tag", toJson "stopping"), ("forced", toJson forced)]
  | .closed => Json.mkObj [("tag", toJson "closed")]
  | .quarantined => Json.mkObj [("tag", toJson "quarantined")]
  | .stopFailed err => Json.mkObj [("tag", toJson "stopFailed"), ("err", toJson err)]
  | .stopUnknown => Json.mkObj [("tag", toJson "stopUnknown")]

private def isTerminalPhase : DrainPhase String → Bool
  | .abortedNoAlloc | .closed => true
  | _ => false

private def gateToJson (g : LeaseGate InstId String) : Json :=
  Json.mkObj [
    ("incarnation", toJson g.incarnation),
    ("phase", phaseToJson g.phase),
    ("nextSeq", toJson g.nextSeq),
    ("extLeases", toJson g.extLeases),
    ("depLeases", toJson g.depLeases),
    ("stopClaims", toJson g.stopClaims),
    ("isTerminal", toJson (isTerminalPhase g.phase))
  ]

private def stepDrain (g : LeaseGate InstId String) (s : DrainStepReq) :
    Bool × LeaseGate InstId String × Option Nat :=
  match s.op with
  | "activate" =>
    match activate g with | some g' => (true, g', none) | none => (false, g, none)
  | "abortUnused" =>
    match abortUnused g with | some g' => (true, g', none) | none => (false, g, none)
  | "abortWithPartial" =>
    match abortWithPartial g with | some g' => (true, g', none) | none => (false, g, none)
  | "acquireExt" =>
    match acquireExt g with | some (g', seq) => (true, g', some seq) | none => (false, g, none)
  | "releaseExt" =>
    (true, releaseExt g (s.inc.getD 0) (s.seq.getD 0), none)
  | "acquireDep" =>
    match acquireDep g (s.depInst.getD 0) with | some g' => (true, g', none) | none => (false, g, none)
  | "releaseDep" =>
    (true, releaseDep g (s.inc.getD 0) (s.depInst.getD 0), none)
  | "beginDrain" =>
    match beginDrain g (s.deadline.getD 0) with | some g' => (true, g', none) | none => (false, g, none)
  | "claimNormalStop" =>
    match claimNormalStop g with | some g' => (true, g', none) | none => (false, g, none)
  | "triggerTimeout" =>
    match triggerTimeout g (s.now.getD 0) with | some g' => (true, g', none) | none => (false, g, none)
  | "completeStop" =>
    let out : StopOutcome String :=
      match s.outcome.getD "confirmed" with
      | "confirmed" => .confirmed
      | "failed" => .failed (s.err.getD "")
      | _ => .unknown
    match completeStop g out with | some g' => (true, g', none) | none => (false, g, none)
  | "resolveFault" =>
    match resolveFault g (parseStopEvidence (s.evidence.getD "adapterConfirmed")) with
    | some g' => (true, g', none) | none => (false, g, none)
  | _ => (false, g, none)

private def runDrain (inc : Nat) (tp : String) (steps : List DrainStepReq) : Json :=
  let init : LeaseGate InstId String := Gate.reserve inc (parseTimeoutPolicy tp)
  let (finalGate, revTrace) := steps.foldl (fun (g, tr) stp =>
    let (acc, g', issued) := stepDrain g stp
    let row := Json.mkObj [
      ("op", toJson stp.op),
      ("accepted", toJson acc),
      ("issuedSeq", match issued with | some n => toJson n | none => Json.null),
      ("gate", gateToJson g')
    ]
    (g', row :: tr)) (init, [])
  Json.mkObj [
    ("ok", toJson true),
    ("trace", Json.arr revTrace.reverse.toArray),
    ("final", gateToJson finalGate)
  ]

-- ---- 3. Reconcile Oracle ----

private def mkEffSpec (r : EffectiveSpecReq) : EffectiveSpec String String String String String :=
  { owner := r.owner.getD "owner"
    adapter := r.adapter.getD "state-cell"
    adapterVersion := r.adapterVersion.getD 1
    callbackVersion := r.callbackVersion.getD 1
    config := r.config.getD "{}"
    depSet := r.depSet.getD []
    overlap := if r.overlap.getD "overlapAllowed" == "exclusive" then .exclusive else .overlapAllowed
    conflictKey := r.conflictKey
    timeoutPolicy := parseTimeoutPolicy (r.timeoutPolicy.getD "quarantine") }

private def originToString : IncOrigin → String
  | .acquiring => "acquiring"
  | .staged => "staged"
  | .published => "published"
  | .retiring => "retiring"

private def ticketStateToJson : TicketState String → Json
  | .acquired => Json.mkObj [("tag", toJson "acquired")]
  | .confirmedReleased => Json.mkObj [("tag", toJson "confirmedReleased")]
  | .releaseFailed err => Json.mkObj [("tag", toJson "releaseFailed"), ("err", toJson err)]
  | .releaseUnknown => Json.mkObj [("tag", toJson "releaseUnknown")]

private def reconcileStateToJson (st : ReconcileState String String String String String String) : Json :=
  let curJson := st.current.map (fun (id, inst) => Json.arr #[toJson id, toJson inst])
  let storeJson := st.store.map (fun (inst, rec) =>
    Json.mkObj [
      ("inst", toJson inst),
      ("id", toJson rec.id),
      ("origin", toJson (originToString rec.origin)),
      ("depInsts", Json.arr (rec.depInsts.map (fun (d, di) => Json.arr #[toJson d, toJson di])).toArray),
      ("tickets", toJson rec.tickets),
      ("gate", gateToJson rec.gate)
    ])
  let ledgerJson := st.ticketLedger.map (fun (tid, trec) =>
    Json.mkObj [
      ("tid", toJson tid),
      ("owner", toJson trec.owner),
      ("state", ticketStateToJson trec.state)
    ])
  Json.mkObj [
    ("current", Json.arr curJson.toArray),
    ("store", Json.arr storeJson.toArray),
    ("ticketLedger", Json.arr ledgerJson.toArray),
    ("nextInst", toJson st.nextInst),
    ("nextTicket", toJson st.nextTicket)
  ]

private def stepReconcile (st : ReconcileState String String String String String String)
    (s : ReconcileStepReq) : Bool × ReconcileState String String String String String String × Json :=
  match s.op with
  | "diffPlan" =>
    let D := (s.desired.getD []).map (fun r => (r.id, mkEffSpec r))
    let dp := diffPlan st D
    let extra := Json.mkObj [
      ("affected", toJson dp.affected),
      ("toKeep", toJson dp.toKeep),
      ("toStop", toJson dp.toStop),
      ("toStart", toJson dp.toStart),
      ("directBlockers", toJson dp.directBlockers),
      ("blockerClosure", toJson dp.blockerClosure),
      ("branch", toJson (match dp.branch with | .branchA => "branchA" | .branchB => "branchB"))
    ]
    (true, st, extra)
  | "reserve" =>
    match s.spec with
    | none => (false, st, Json.null)
    | some sr =>
      match reserveInst st sr.id (mkEffSpec sr) with
      | some (st', inst) => (true, st', Json.mkObj [("inst", toJson inst)])
      | none => (false, st, Json.null)
  | "bindDep" =>
    match bindDep st (s.inst.getD 0) (s.dep.getD "") (s.depInst.getD 0) with
    | some st' => (true, st', Json.null) | none => (false, st, Json.null)
  | "acquireTicket" =>
    match acquireTicket st (s.inst.getD 0) with
    | some (st', tid) => (true, st', Json.mkObj [("tid", toJson tid)])
    | none => (false, st, Json.null)
  | "releaseTicket" =>
    let out : TicketState String :=
      match s.ticketOutcome.getD "confirmedReleased" with
      | "confirmedReleased" => .confirmedReleased
      | "releaseFailed" => .releaseFailed (s.err.getD "")
      | "releaseUnknown" => .releaseUnknown
      | _ => .acquired
    match releaseTicket st (s.inst.getD 0) (s.tid.getD 0) out with
    | some st' => (true, st', Json.null) | none => (false, st, Json.null)
  | "stageReady" =>
    match stageReady st (s.inst.getD 0) with
    | some st' => (true, st', Json.null) | none => (false, st, Json.null)
  | "abortUnused" =>
    match abortUnusedAndReleaseDeps st (s.inst.getD 0) with
    | some st' => (true, st', Json.null) | none => (false, st, Json.null)
  | "abortWithPartial" =>
    match abortWithPartialInst st (s.inst.getD 0) with
    | some st' => (true, st', Json.null) | none => (false, st, Json.null)
  | "retireStaged" =>
    match retireStaged st (s.inst.getD 0) (s.deadline.getD 0) with
    | some st' => (true, st', Json.null) | none => (false, st, Json.null)
  | "publishCommit" =>
    let nc := (s.newCurrent.getD []).map (fun p => (p.id, p.inst))
    match CordisHost.Reconcile.publishCommit st nc (s.deadline.getD 0) with
    | some st' => (true, st', Json.null) | none => (false, st, Json.null)
  | "withdraw" =>
    match withdrawForCloseOrExclusive st (s.keptIds.getD []) (s.deadline.getD 0) with
    | some st' => (true, st', Json.null) | none => (false, st, Json.null)
  | "confirmClose" =>
    match confirmCloseAndReleaseDeps st (s.inst.getD 0) (s.confirmed.getD true) with
    | some st' => (true, st', Json.null) | none => (false, st, Json.null)
  | "resolveFault" =>
    match resolveFaultAndReleaseDeps st (s.inst.getD 0) (parseStopEvidence (s.evidence.getD "adapterConfirmed")) with
    | some st' => (true, st', Json.null) | none => (false, st, Json.null)
  | "gateStep" =>
    let act : Option (LiveGateAction String) :=
      match s.gateAction.getD "" with
      | "acquireExt" => some .acquireExt
      | "releaseExt" => some (.releaseExt (s.inst.getD 0) (s.seq.getD 0))
      | "claimNormalStop" => some .claimNormalStop
      | "triggerTimeout" => some (.triggerTimeout (s.now.getD 0))
      | "failStop" => some (.failStop (s.err.getD ""))
      | "unknownStop" => some .unknownStop
      | _ => none
    match act with
    | none => (false, st, Json.null)
    | some a =>
      match gateStepInst st (s.inst.getD 0) a with
      | some st' => (true, st', Json.null) | none => (false, st, Json.null)
  | _ => (false, st, Json.null)

private def runReconcile (steps : List ReconcileStepReq) : Json :=
  let init : ReconcileState String String String String String String := ReconcileState.empty
  let (finalSt, revTrace) := steps.foldl (fun (st, tr) s =>
    let (acc, st', extra) := stepReconcile st s
    let row := Json.mkObj [
      ("op", toJson s.op),
      ("accepted", toJson acc),
      ("extra", extra),
      ("state", reconcileStateToJson st')
    ]
    (st', row :: tr)) (init, [])
  Json.mkObj [
    ("ok", toJson true),
    ("trace", Json.arr revTrace.reverse.toArray),
    ("final", reconcileStateToJson finalSt)
  ]

private def handleRequest (req : Request) : Json :=
  match req with
  | .reachable prog seeds =>
    let p := prog.map (fun e => (e.label, ({ next := e.next, childEntry := e.childEntry } : StageNode String)))
    Json.mkObj [("ok", toJson true), ("labels", toJson (reachableLabels p seeds))]
  | .slot base pred unmod allowRw ops =>
    runSlot base pred unmod allowRw ops
  | .probe allNodes activeInProbe supplied externalReserved completedOmitted remaining =>
    let pfx := mkPrefix allNodes activeInProbe supplied externalReserved completedOmitted remaining
    let entries := deferredRankEntries pfx
    let arr := entries.map (fun (k, r) => Json.arr #[toJson k, rankToJson r])
    Json.mkObj [("ok", toJson true), ("deferred", Json.arr arr.toArray)]
  | .checkSlotErrors allNodes activeInProbe supplied externalReserved completedOmitted remaining activeSlots =>
    let pfx := mkPrefix allNodes activeInProbe supplied externalReserved completedOmitted remaining
    let slots : List (String × Slot String Int) := activeSlots.map (fun a => (a.key, buildRawSlot a))
    Json.mkObj [("ok", toJson true), ("passes", toJson (checkSlotErrors pfx slots))]
  | .childCycles plugin hasOverride override =>
    let p := mkPluginSpec plugin
    let pl : Placement String := ⟨hasOverride, override⟩
    let validDesc := descriptorValid p pl
    let acyclic := checkChildCycles p pl
    Json.mkObj [("ok", toJson true), ("descriptorValid", toJson validDesc), ("acyclic", toJson (validDesc && acyclic))]
  | .compileStages plugin hasOverride override installed =>
    let p := mkPluginSpec plugin
    let pl : Placement String := ⟨hasOverride, override⟩
    let cp := compilePlugin "h" 1 p pl installed
    let (pStages, instStages, declStages) := compilePluginStagesSorted kwLt p pl installed
    Json.mkObj [
      ("ok", toJson true),
      ("parent", toJson (pStages.map stageOpToString)),
      ("parentRequires", toJson cp.parent.requires),
      ("parentProvides", toJson cp.parent.provides),
      ("installChildren", toJson (instStages.map (fun xs => xs.map stageOpToString))),
      ("declChildren", toJson (declStages.map (fun xs => xs.map stageOpToString))),
      ("declChildRequires", toJson (cp.declChildren.map (fun (cf, _) => cf.requires))),
      ("declChildProvides", toJson (cp.declChildren.map (fun (cf, _) => cf.provides)))
    ]
  | .cascade handles root cascade =>
    let hs : List (HandleInfo String String) :=
      handles.map (fun h => ⟨h.id, h.owned, h.installed, h.targets, h.requires, h.active, h.legacy⟩)
    match cascadeHandles hs root cascade with
    | none => Json.mkObj [("ok", toJson false)]
    | some retired => Json.mkObj [("ok", toJson true), ("retired", toJson retired)]
  | .separation target entryPred base layers =>
    runSeparation (target.getD "slot") (entryPred.getD "any") (base.getD []) layers
  | .drain inc tp steps =>
    runDrain (inc.getD 0) (tp.getD "quarantine") steps
  | .reconcile req =>
    runReconcile req.steps

partial def loop (stdin : IO.FS.Stream) (stdout : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then
    return ()
  let trimmed := line.trim
  if !trimmed.isEmpty then
    let response :=
      match Json.parse trimmed >>= fromJson? (α := Request) with
      | .ok req => handleRequest req
      | .error msg => Json.mkObj [("ok", toJson false), ("parseError", toJson msg)]
    stdout.putStrLn response.compress
    stdout.flush
  loop stdin stdout

end CordisHostCheck

def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  CordisHostCheck.loop stdin stdout
