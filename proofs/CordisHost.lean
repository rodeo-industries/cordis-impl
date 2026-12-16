import CordisHost.Program
import CordisHost.Slot
import CordisHost.Compiler
import CordisHost.Probe
import CordisHost.Lifecycle
import CordisHost.Quiescence
import CordisHost.Separation
import CordisHost.Drain
import CordisHost.Reconcile
import Cordis.AxiomAudit

/-!
Root module for the `CordisHost` verification library.

Audits every declaration under `CordisHost` (`Program`, `Slot`, `Compiler`,
`Probe`, `Lifecycle`, `Quiescence`, `Separation`, `Drain`, `Reconcile`) with
`--trust=0`, `-DautoImplicit=false`, and `-DwarningAsError=true` to confirm
only standard Lean axioms are used.
-/
run_cmd Cordis.AxiomAudit.check `CordisHost
