import CombUnipotent.Annihilator.LayerOrbit
import CombUnipotent.Analysis.ThetaFactor

/-! # Matrix coefficients and extended quotient maps
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical
open BMSZ.Analysis.SectionTen.HarishChandra hiding Factor

theorem HCModule.compact_continuous {D : LieData} {A : SmoothGroup} {F : RealFormData A D}
    {S : RealSetting F} (X : HCModule S) :
  weakContinuous X.action := by
  intro x L
  obtain ⟨u, v, h, _⟩ := X.differential x L (0 : S.K.lie)
  rw [funext h]
  exact (Complex.continuous_ofReal.comp u.prop.continuous).add
    (continuous_const.mul (Complex.continuous_ofReal.comp v.prop.continuous))

namespace Composition

theorem extend_factor {R : Type} [Ring R] [Algebra ℂ R] {M N : Fibre R}
    {U V : Submodule ℂ M.V} (f : Factor M N U V) :
  ∃ g : BMSZ.Analysis.SectionTen.HarishChandra.Factor (U ⊓ V) V N.V, ∀ v : V, g.q v.val = f.q v := by
  obtain ⟨q, hq⟩ := f.q.exists_extend
  obtain ⟨j, hj⟩ := f.q.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr f.surj)
  refine ⟨⟨q, V.subtype.comp j, fun x ↦ (j x).prop, ?_, ?_⟩, fun v ↦ LinearMap.congr_fun hq v⟩
  · intro x
    exact (LinearMap.congr_fun hq (j x)).trans (LinearMap.congr_fun hj x)
  intro y hy
  have h : q y = f.q ⟨y, hy⟩ := LinearMap.congr_fun hq ⟨y, hy⟩
  rw [h, f.kernel, Submodule.mem_inf, and_iff_left hy]

end Composition

end BMSZ.Counting.Continuation.AV
