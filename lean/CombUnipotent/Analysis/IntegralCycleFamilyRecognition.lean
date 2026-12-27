import CombUnipotent.Analysis.IntegralCycleFamilyWeakDiagrams
import CombUnipotent.Analysis.IntegralFockHalfCharacter

/-! # Descent of the shared compact action on genuine representations -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open InductionStep BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open MeasureTheory QuotientDual Symplectic PolynomialImage Heisenberg
open scoped Classical Fibres
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

namespace Weak
open SquareRoot
variable {A : ClassicalGroup} (d : A.CoverData)
  {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  {π : A.G →* (X →L[ℂ] X)}

/-- The shared vacuum is a continuous compact character, also on the
metaplectic cover where it is the inverse determinant square root. -/
theorem real_shared : RealMatrix (shared A) (compact d.standard.line) := by
  refine ⟨shared_covers d,fun k ↦ k.prop,continuous_pi fun a ↦ ?_,?_⟩
  · let L := LinearMap.toMatrix A.space.polarBasis A.space.polarBasis
    have h := (a.comp L.symm.toLinearMap).continuous_of_finiteDimensional.comp
      (A.native.native.continuous.comp (A.native.cover.cont.comp
        (continuous_subtypeVal (p := (· ∈ A.native.K)))))
    have hm (k : A.native.K) :
        (a.comp L.symm.toLinearMap) (A.matrix.matrix (A.native.cover.proj k.val)) =
          PolynomialImage.coords (shared A) (compact d.standard.line) k a := by
      change a (L.symm (L (A.matrix.rep (A.native.cover.proj k.val)).val.toLinearMap)) =
        a ((shared A).rep (compact d.standard.line k)).toLinearMap
      rw [LinearEquiv.symm_apply_apply]
      rfl
    simpa only [Function.comp_def,hm] using h
  · have hc : Continuous (factor d.standard.line) := by
      by_cases ha : A.sig.kind = .M
      · have hu : Two.unitaryGrade A.sig.kind := by simp [Two.unitaryGrade,ha]
        exact (A.native.continuous_active d.finite d.standard.line hu).congr
          (fun k ↦ (ite_eq_left ha).symm)
      exact (continuous_const (y := (1 : ℂ))).congr fun _ ↦ (ite_eq_right ha).symm
    refine (hc.comp continuous_inv).congr (fun k ↦ ?_)
    change factor d.standard.line k⁻¹ =
      root _ _ (compact d.standard.line k)⁻¹
    rw [← map_inv]
    rfl

/-- The two signs at a nontrivial lift of the identity cancel. -/
theorem kernel_cancel (hg : InductionStep.Genuine A.native.defining π)
    (k : A.native.K) (hk : A.native.defining.data.rep k.val = 1) (x : X) :
    (shared A).vacuum (compact d.standard.line k) • π k.val x = x := by
  by_cases h : k.val = 1
  · have he : k = 1 := Subtype.ext h
    rw [he,map_one,map_one,Subgroup.coe_one,map_one,one_smul]
    rfl
  have hm : A.sig.kind = .M := by
    by_contra hn
    exact h (d.standard.faithful hn (hk.trans (map_one _).symm))
  have hv : root A.space A.sig.kind (compact d.standard.line k) = -1 := by
    change factor d.standard.line k = _
    simp only [factor,hm,↓reduceIte]
    exact d.standard.line.deck hm hk h
  change root A.space A.sig.kind (compact d.standard.line k)⁻¹ • _ = _
  rw [map_inv,hv,inv_neg,inv_one,hg hm _ hk h,neg_one_smul,neg_neg]

theorem factors (hg : InductionStep.Genuine A.native.defining π) :
    Factors (shared A) (compact d.standard.line) A.native.K.subtype π := by
  intro k l e x _
  have he : A.native.defining.data.rep k.val = A.native.defining.data.rep l.val := Subtype.ext e
  have h : A.native.defining.data.rep (l⁻¹*k).val = 1 := by
    rw [Subgroup.coe_mul,Subgroup.coe_inv,map_mul,map_inv,he,inv_mul_cancel]
  have heq := kernel_cancel d hg _ h x
  let z := (shared A).vacuum.comp (compact d.standard.line)
  change z k • π k.val x = z l • π l.val x
  calc
    _ = z (l*(l⁻¹*k)) • π (l*(l⁻¹*k)).val x := by rw [mul_inv_cancel_left]
    _ = z l • π l.val (z (l⁻¹*k) • π (l⁻¹*k).val x) := by
      rw [map_mul z,Subgroup.coe_mul,map_mul π,map_smul,mul_smul]
      rfl
    _ = _ := by rw [show z (l⁻¹*k) • π (l⁻¹*k).val x = x from heq]

end Weak

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
