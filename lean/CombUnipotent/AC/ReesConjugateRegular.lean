import CombUnipotent.AC.ReesFiniteExpansion
import CombUnipotent.AC.ReesCompactMean
import CombUnipotent.AC.LocalAction

/-! # Regular coefficients of the conjugates of a linear map
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module Analysis.SectionTen.Moment OrbitFibre
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped Classical

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    [FiniteDimensional ℂ V] {Q : ClassicalSpace V} {s : Cover G Q}
variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    {v : G →* End ℂ X} {u : G →* End ℂ Y}
    (hr : Rational s v) (ht : Rational s u) (j : Y →ₗ[ℂ] X)

include hr ht in
theorem conjugate_regular (hs : ClassicalCover s) (y : Y) (l : Dual ℂ X) :
    (fun g ↦ l (v g⁻¹ (j (u g y)))) ∈ CoverRing.ring s := by
  obtain ⟨n,e,L,he⟩ := finite_expansion (fun g ↦ u g y)
    (Mixed.local_of_rational ht y).1
  have E : (fun g ↦ l (v g⁻¹ (j (u g y)))) =
      ∑ i : Fin n, (fun g ↦ L i (u g y)) * (fun g ↦ l (v g⁻¹ (j (e i)))) := by
    funext g
    refine (congrArg (fun z ↦ l (v g⁻¹ (j z))) (he g)).trans ?_
    simp only [map_sum,map_smul,smul_eq_mul,Finset.sum_apply,Pi.mul_apply]
  rw [E]
  exact Submodule.sum_mem (CoverRing.ring s).toSubmodule (fun i _ ↦
    (CoverRing.ring s).mul_mem (CoverRing.rational s ht y (L i))
      (inverse_regular hs (CoverRing.rational s hr (j (e i)) l)))

end BMSZ.AC.Rees
