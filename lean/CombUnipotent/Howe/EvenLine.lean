import CombUnipotent.Howe.EvenFixed
import CombUnipotent.Howe.WeylRanges

/-! # The oscillator kernel for one orthogonal variable -/

noncomputable section
namespace BMSZ.Howe
open Module Analysis.SectionTen.Moment Fock ClassicalSpace
open Complex (I)
open scoped Classical

open BMSZ.AC BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Theory.Annihilator
open BMSZ.Counting.Continuation UniversalEnvelopingAlgebra
attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V W X : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [AddCommGroup X] [Module ℂ X]
  {P : ClassicalSpace V} {Q : ClassicalSpace W} (hd : P.IsHoweDual Q)
  {ρ : (V →ₗ[ℂ] W) →ₗ[ℂ] End ℂ X}
  (h : Quantization.CCR (P.howeSpace Q hd) ρ)

omit [FiniteDimensional ℂ V] in
theorem line_rotations (hw : finrank ℂ W = 1) (g) (hg : g ∈ (Isometry.positive Q).postHowe V) :
    ∃ c : ℂ, c*c = 1 ∧ ∀ x, g x = c • x := by
  obtain ⟨k,rfl⟩ := hg
  obtain ⟨c,hc,_⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hw k.val.toLinearMap
  have h (w : W) : k.val w = c • w := LinearMap.congr_fun hc w
  refine ⟨c,?_,fun x ↦ LinearMap.ext fun v ↦ h (x v)⟩
  have : Nontrivial W := Module.finrank_pos_iff.mp (by omega : 0 < finrank ℂ W)
  obtain ⟨w,hw⟩ := exists_ne (0 : W)
  obtain ⟨z,hz⟩ := not_forall.mp (mt (Q.nondegenerate.1 w) hw)
  have he : Q.B (k.val w) (k.val z) = Q.B w z := k.prop.1.1 w z
  rw [h,h,LinearMap.BilinForm.smul_left,LinearMap.BilinForm.smul_right,← mul_assoc] at he
  exact mul_right_cancel₀ hz (he.trans (one_mul _).symm)

theorem targetWeyl_maximal [Nontrivial X] (hw : finrank ℂ W = 1) :
    IsCoatom (TwoSidedIdeal.ker (targetWeyl hd h)) :=
  (weyl h).inside_maximal (P.howeSpace Q hd).nondegenerate _ (targetWeyl_range hd h)
    (line_rotations hw)

end BMSZ.Howe
