import CombUnipotent.Cayley.Sum

/-! # Real and graded signed rows agree on the two images of (9.2) -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

namespace Blocks
open StringSpace Block BMSZ.Orbit.OrthogonalFamily Moment Moment.Strings

variable {C : ClassicalSpace V} {l : ℕ} (A : StringFamily C l)

theorem peak (i : Fin l) :
    Peak (total A).space (A.M i).space (triple A).X i.val (embed A i) := by
  refine Peak.of_L (level A i) (independent A i) (A.dot i).symm (fun x ↦ ?_)
  funext j
  change L (A.M j).space j.val (embed A i x j) =
    (phase ((-1:ℂ)^i.val) • embed A i ((A.M i).space.L x)) j
  rw [Pi.smul_apply,embed,comp_apply,comp_apply,LinearMap.single_apply,LinearMap.single_apply]
  by_cases h : j = i
  · subst j
    rw [Pi.single_eq_same,Pi.single_eq_same,phase_crest]
  · rw [Pi.single_eq_of_ne h,Pi.single_eq_of_ne h,map_zero,smul_zero]

/-- On the same classical space, the real primitive indices of E give
exactly the graded kernel multiplicities of X. -/
theorem rows : Signed.Reads (total A).space (triple A).X ((triple A).e.read l) := by
  rw [read,A.read]
  exact (Moment.Strings.compare (A := fun i ↦ (A.M i).space) (triple A).minus
    (embed A) (peak A) (LinearEquiv.refl ℂ A.module)).2

theorem signature :
    (total A).space.gradingSignature = A.family.space.gradingSignature :=
  (identity A).toPreserves.signature

end Blocks

end BMSZ.Cayley
