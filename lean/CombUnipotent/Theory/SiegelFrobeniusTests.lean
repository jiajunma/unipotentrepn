import CombUnipotent.Theory.SiegelFrobeniusAverage

/-! # Continuous functionals separating the individual images -/

noncomputable section

namespace BMSZ.Theory.SiegelFrobenius
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact

attribute [local instance] model_poly polynormable_quotient first_quotient full_smul full_t2
  dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large
variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} (P : F.SiegelFactors) (i : Cases s xs)
open StarExact.IntegralTests
open MeasureTheory

def test (r : Characters s) : Space P →L[ℂ] ℂ :=
  let u : C(R.native.K,ℂ) := ⟨fun a ↦ (weight F i a)⁻¹,
    (regular F i).inv₀ (SiegelFourier.nonzero _)⟩
  let b : C(R.native.K,ℂ) →L[ℂ] ℂ := ⟨Cutoff.form R.dk u,SiegelFourier.bounded R.dk u⟩
  b.comp (value P r)

theorem test_apply (r : Characters s) (x : Space P) :
    test P i r x = ∫ a : R.native.K, (weight F i a)⁻¹ * value P r x a ∂R.dk := rfl

theorem detects (e : Copy P i) : test P i e.j (e.map (SiegelRankOne.vector F i)) ≠ 0 := by
  have hm : R.dk.real Set.univ ≠ 0 := (ENNReal.toReal_pos
    (isOpen_univ.measure_pos R.dk Set.univ_nonempty).ne' (measure_ne_top _ _)).ne'
  have he (a : R.native.K) :
      (weight F i a)⁻¹ * value P e.j (e.map (SiegelRankOne.vector F i)) a =
      value P e.j (e.map (SiegelRankOne.vector F i)) 1 := by
    rw [← translate,← e.equivariant,vector,map_smul,map_smul,smul_apply,smul_eq_mul,
      inv_mul_cancel_left₀ (SiegelFourier.nonzero _ _)]
  rw [test_apply]
  simp only [he,integral_const]
  exact smul_ne_zero hm e.detects

theorem kills_other (hc : Closed P) (hs : Separate P) (r : Characters s)
    {j : Cases s xs} (e : Copy P j) (hij : i ≠ j) (x : F.space j) :
    test P i r (e.map x) = 0 := by
  obtain ⟨y,hy,hv⟩ := projected P i e x
  have hz : e.map y = 0 := by
    by_contra hn
    apply hij
    refine hs _ (e.stable hc) e.minimal i j ?_ e.occurs
    refine ⟨e.map y,⟨y,rfl⟩,hn,fun a ↦ ?_⟩
    rw [← e.equivariant,hy,map_smul]
  let φ := (ContinuousMap.evalCLM ℂ (M := ℂ) 1).comp ((value P r).comp e.map)
  have h := hv φ
  simp only [φ,ContinuousLinearMap.comp_apply,ContinuousMap.evalCLM_apply,
    e.equivariant,translate] at h
  rw [test_apply,← h,hz,map_zero]
  rfl

end BMSZ.Theory.SiegelFrobenius
