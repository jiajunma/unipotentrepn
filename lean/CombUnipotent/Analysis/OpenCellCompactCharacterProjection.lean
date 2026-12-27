import CombUnipotent.Analysis.OpenCellCompactCharacterPlane

/-! # A matrix averaging criterion for the real centre -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal InnerProductSpace
namespace Siegel
open ContinuousLinearMap
variable {U I : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
namespace Datum
variable (D : Datum I U)
open InnerProductSpace

theorem central_projection (P : (U →L[ℝ] U) → (U →L[ℝ] U)) (B : U → U → (U →L[ℝ] U)) {c : ℝ} (hc : c ≠ 0)
    (hp : ∀ X, P X ∈ D.levi) (hl : ∀ (Z : D.levi) X, P (Z.val*X) = Z.val*P X)
    (hb : ∀ e v y, P (rankOne ℝ v e) y = B e y v)
    (ha : ∀ e y, P (B e y) = (c * ⟪e,y⟫_ℝ) • (1:(U →L[ℝ] U))) :
    D.Central := by
  intro Z hZ
  rcases subsingleton_or_nontrivial U with h | h
  · exact ⟨0,Subtype.ext (ContinuousLinearMap.ext fun _ ↦ Subsingleton.elim _ _)⟩
  obtain ⟨e,he⟩ := exists_ne (0:U)
  have he' : c * ⟪e,e⟫_ℝ ≠ 0 := mul_ne_zero hc (mt inner_self_eq_zero.mp he)
  have hz : Z.val * B e e = B e (Z.val e) := by
    apply ContinuousLinearMap.ext
    intro x
    change Z.val (B e e x) = B e (Z.val e) x
    rw [← hb,← hb]
    exact DFunLike.congr_fun (congrArg Subtype.val (hZ ⟨_,hp (rankOne ℝ x e)⟩)) e
  have h := congrArg P hz
  rw [hl,ha,ha,mul_smul_comm,mul_one] at h
  refine ⟨(c * ⟪e,e⟫_ℝ)⁻¹ * (c * ⟪e,Z.val e⟫_ℝ),Subtype.ext ?_⟩
  rw [Submodule.coe_smul_of_tower,mul_smul,show (c * ⟪e,Z.val e⟫_ℝ) • D.eye.val =
      (c * ⟪e,e⟫_ℝ) • Z.val from h.symm,inv_smul_smul₀ he']

theorem central_full (h : ∀ X, X ∈ D.levi) : D.Central :=
  D.central_projection id (fun e y ↦ ⟪e,y⟫_ℝ • (1:(U →L[ℝ] U))) (c := 1) one_ne_zero h
    (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ ↦ by rw [one_mul];rfl)

theorem central_real (ha : ∀ i, ∃ t : ℝ, D.a i = t • (1:(U →L[ℝ] U))) : D.Central := by
  apply D.central_full
  intro X i
  obtain ⟨t,ht⟩ := ha i
  rw [ht,mul_smul_comm,smul_mul_assoc,one_mul,mul_one]

end Datum
end Siegel
end Compact
end BMSZ.Analysis.OpenCell
