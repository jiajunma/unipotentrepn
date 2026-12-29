import CombUnipotent.Howe.DualOrbital
import CombUnipotent.Analysis.NativeRallisSourceSeparating
import CombUnipotent.Analysis.NativeBar

/-!
# A separating family of test integrals

Use the positive Hermitian norm constructed from the descending
chain condition. Its diagonal detects a vector at the identity.
A nonnegative Schwartz test makes the real part of the integral
strictly positive.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Duality
open Moment.Cycle.Stabilizer.FamilyBounds Bar MeasureTheory QuotientDual
open _root_.BMSZ.Analysis.Positive RallisRange.SourceNorms

variable {A : ClassicalGroup} {d : A.CoverData} {E : Type}
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    {π : A.G →* (E →L[ℂ] E)}

theorem detecting_form (a : CasselmanWallach d π) :
    ∃ (J : Pairing E (Bar E)) (p : Seminorm ℂ E),
      (Continuous fun z : E × Bar E ↦ J z.1 z.2) ∧
      (∀ x, J x (toBar x) = ↑((p x)^2)) ∧ ∀ x, p x = 0 → x = 0 := by
  let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  obtain ⟨p,⟨F,hF⟩,hp⟩ := separating_norm a
  let q := p.p.comp (ofBar (E := E)).toLinearMap
  have hq : Continuous q := p.cont.comp ofBar.continuous
  refine ⟨conjugatePair F,p.p,pairing_continuous _ p.cont hq (C := 1) ?_,hF,hp⟩
  intro x y
  rw [one_mul,mul_comm]
  exact HasForm.bounded hF (ofBar y) x

theorem orbital_separates (a : SmoothModerate A π)
    {J : Pairing E (Bar E)} {p : Seminorm ℂ E}
    (hc : Continuous fun z : E × Bar E ↦ J z.1 z.2)
    (hd : ∀ x, J x (toBar x) = ↑((p x)^2)) (hp : ∀ x, p x = 0 → x = 0)
    {B : Pairing E (CompletedTensor (Bar E) (Tests A))}
    (h : ∀ x y (f : Tests A),
      Integrable (fun g ↦ J (π g⁻¹ x) (conjugateAction π g⁻¹ y) * f (matrixAction A g)) A.dg ∧
      B x (pureTensor y f) =
        ∫ g, J (π g⁻¹ x) (conjugateAction π g⁻¹ y) * f (matrixAction A g) ∂A.dg)
    (x : E) (hx : ∀ z, B x z = 0) : x = 0 := by
  obtain ⟨f,hf,hn⟩ := positive_test A
  let v (g : A.G) := J (π g⁻¹ x) (conjugateAction π g⁻¹ (toBar x)) * f (matrixAction A g)
  have hv : Continuous v := (hc.comp (((a.strong x).comp continuous_inv).prodMk
    ((a.conjugate.strong (toBar x)).comp continuous_inv))).mul
      (f.continuous.comp (matrix_cont A))
  have he (g) : (v g).re = (p (π g⁻¹ x))^2 * (f (matrixAction A g)).re := by
    change (J (π g⁻¹ x) (toBar (π g⁻¹ x)) * f (matrixAction A g)).re = _
    rw [hd,Complex.re_ofReal_mul]
  have hi : Integrable v A.dg := (h x (toBar x) f).1
  apply hp
  by_contra hne
  have h1 : (v 1).re ≠ 0 := by
    rw [he,inv_one,map_one,hf,Complex.one_re,mul_one]
    exact pow_ne_zero _ hne
  have hn' : ∀ g, 0 ≤ (v g).re := fun g ↦ (he g).symm ▸ mul_nonneg (sq_nonneg _) (hn _)
  have hpos := integral_pos_of_integrable_nonneg_ne_zero (x := 1) hv.re hi.re hn' h1
  apply hpos.ne'
  rw [integral_re hi]
  have hz : (∫ g, v g ∂A.dg) = 0 := (h x (toBar x) f).2.symm.trans (hx _)
  rw [hz,map_zero]

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Duality
