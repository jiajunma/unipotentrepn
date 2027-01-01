import CombUnipotent.Annihilator.PairAction
import CombUnipotent.Annihilator.SimpleCyclic
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! # Finite compressions for the residual simple pairs

The differentiated and compact operators act on the entire module. The
trace is taken only on a finite dimensional space with a chosen inclusion
and retraction. No irreducibility of the compression is required.
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {R W : Type} [Ring R] [Algebra ℂ R] [AddCommGroup W] [Module ℂ W]

/-- Use the action of the given algebra, without installing a global instance. -/
abbrev windowAction (M : Fibre R) : Module R M.V :=
  Module.compHom M.V M.d.toRingHom

/-- The compressed trace with inclusion and retraction specified separately. -/
def windowTrace (M : Fibre R) (u : W →ₗ[ℂ] M.V) (p : M.V →ₗ[ℂ] W) (a : R) : ℂ :=
  LinearMap.trace ℂ W (p.comp ((M.d a).comp u))

end BMSZ.Counting.Continuation.AV.Packet
