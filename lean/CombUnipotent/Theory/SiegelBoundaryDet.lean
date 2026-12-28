import CombUnipotent.Theory.SiegelDistributionBridge

/-! # Determinants on the compact part of the stabilizer -/

noncomputable section

namespace BMSZ.Theory.SiegelBoundary
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open SiegelSeed
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} (D : Frame C) {g : C.realGroup}
  (hg : Keeps D.X g) (hk : g.val ∈ C.compactGroup)

include hk in
theorem full_block : Fock.full g = LinearMap.det (D.block hg) ^ 2 := by
  let e := D.X.equivMapOfInjective C.L C.inverter.val.injective
  let b := g.val.toLinearMap.restrict (D.compact_levi hg hk).2
  have he : e.toLinearMap.comp ((D.block hg).comp e.symm.toLinearMap) = b := by
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := e.surjective x
    change e (D.block hg (e.symm (e y))) = b (e y)
    rw [LinearEquiv.symm_apply_apply]
    exact Subtype.ext (hk.2 y.val)
  have hd : LinearMap.det b = LinearMap.det (D.block hg) := by rw [← he,LinearMap.det_conj]
  rw [sq,← hd]
  exact (LinearMap.det_eq_det_restrict_mul_of_isCompl D.split (f := g.val.toLinearMap)
    hg (D.compact_levi hg hk).2).trans (congrArg (· * LinearMap.det b) hd.symm)

include hg hk in
theorem full_one : Fock.full g = 1 := by
  rcases mul_self_eq_one_iff.mp (Fock.full_square g) with h|h
  · exact h
  have hc := D.det_real hg hk
  rw [D.det hg hk] at hc
  rw [full_block D hg hk,sq] at h
  have hb := Complex.mul_conj (LinearMap.det (D.block hg))
  rw [hc,Complex.normSq_eq_norm_sq,h] at hb
  have he := congrArg Complex.re hb
  rw [Complex.neg_re,Complex.one_re,Complex.ofReal_re] at he
  nlinarith [sq_nonneg ‖LinearMap.det (D.block hg)‖]

include hg hk in
theorem grade_square : LinearMap.det (OrthogonalSum.positive C g) ^ 2 = 1 := by
  rw [D.det hg hk,← full_block D hg hk,full_one D hg hk]

end BMSZ.Theory.SiegelBoundary
