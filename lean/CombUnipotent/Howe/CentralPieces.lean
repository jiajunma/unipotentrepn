import CombUnipotent.Howe.CentralRestriction
import CombUnipotent.Annihilator.PBW

/-! # Compatibility of the central projection with every matrix PBW step -/

noncomputable section
namespace BMSZ.Theory.CentralTrace
open Paper.JAMS Paper.JAMS.AdjointSpace Paper.JAMS.Family UniversalEnvelopingAlgebra
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
open Counting.Continuation
variable {f : Family} {n : ℕ}

theorem bracket_degree {A : Type} [Ring A] [Algebra ℂ A] (F : MixedBound.Filtered A)
    {x : A} (hx : x ∈ F.V) (k : ℕ) (v : A) (hv : v ∈ F.V ^ k) : x*v - v*x ∈ F.V ^ k := by
  induction k generalizing v with
  | zero =>
    rw [pow_zero] at hv
    obtain ⟨c,rfl⟩ := Submodule.mem_one.mp hv
    rw [Algebra.commutes,sub_self]
    exact Submodule.zero_mem _
  | succ k ih =>
    rw [pow_succ] at hv ⊢
    refine Submodule.mul_induction_on hv ?_ ?_
    · intro y hy z hz
      have e : x*(y*z) - y*z*x = (x*y-y*x)*z + y*(x*z-z*x) := by noncomm_ring
      rw [e]
      exact Submodule.add_mem _ (Submodule.mul_mem_mul (ih y hy) hz)
        (Submodule.mul_mem_mul hy (F.commutator x hx z hz))
    intro y z hy hz
    rw [mul_add,add_mul,add_sub_add_comm]
    exact Submodule.add_mem _ hy hz

/-- The central projection for the word filtration, defined on the union of all steps. -/
def projection (f : Family) (n : ℕ) : f.U n →ₗ[ℂ] Subalgebra.center ℂ (f.U n) :=
  project (generators f n) (realize_all (generators f n) generator_realized)

theorem projection_piece (k : ℕ) {u : f.U n}
    (hu : u ∈ (AV.enveloping (f.Lie n)).filt.V ^ k) :
    (projection f n u).val ∈ (AV.enveloping (f.Lie n)).filt.V ^ k := by
  apply project_mem (generators f n) (realize_all (generators f n) generator_realized) _ _ hu
  intro x
  exact bracket_degree _ ((AV.enveloping (f.Lie n)).gen x).prop k

theorem projection_ideal (I : TwoSidedIdeal (f.U n)) {u : f.U n} (hu : u ∈ I) :
    (projection f n u).val ∈ I :=
  project_ideal _ _ I hu

theorem projection_center (z : Subalgebra.center ℂ (f.U n)) : projection f n z.val = z :=
  project_center _ _ z

theorem projection_cyclic (u v : f.U n) : projection f n (u*v) = projection f n (v*u) :=
  project_cyclic _ _ u v

theorem projection_mul (z : Subalgebra.center ℂ (f.U n)) (u : f.U n) :
    projection f n (z.val*u) = z * projection f n u :=
  project_mul _ _ _ _

end BMSZ.Theory.CentralTrace
