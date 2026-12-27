import CombUnipotent.Theory.GoodSingletonApplication

/-! # Determinant action on the actual filtered model -/

noncomputable section

namespace BMSZ.Theory.GoodCharacter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open Analysis.SectionTen Analysis.SectionTen.Moment
open GoodTower GoodCoinvariant GoodParameter GoodSingleton
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalSpace.PolarOrbit
open _root_.ACResult _root_.ILS Orbit.MYD

variable {S : Stage} (d : S.toClassicalGroup.CoverData) (xs : DualPart)
  (h : OrthogonalSign S) (χ : UnitaryCharacter S.G) (p q : ℕ)
  (he : ∀ k : S.native.K, χ.val k = Characters.restriction S k p q)
  {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [ContinuousSMul ℂ X] {t : S.G →* (X →L[ℂ] X)} {v : MarkedCycle}

include h he

/-- A twist preserves the very filtration realizing the marked cycle.
The restriction to the maximal compact controls the two row signs. -/
theorem orbit (hv : onOrbit d xs t v) :
    onOrbit d xs (χ.twist t) (linearTwist ((-1)^p) ((-1)^q) v) := by
  have hε : S.space.ε = 1 := by
    rw [S.native.matched.eps, Analysis.Polar.Lie.sign, Analysis.Polar.Lie.diagonal]
    rcases h with h|h <;> rw [h] <;> rfl
  obtain ⟨hm,F,f,hf,hp⟩ := hv
  obtain ⟨u,hu,hw⟩ := filtered_pair (index S.toClassicalGroup xs)
    (shared_normal _) (kind _) (shared_correction _) (shared_covers d)
    (Characters.native_sign S h) hε f (PolynomialImage.doubles S d.finite)
    p q χ.val (Characters.quadratic S h χ.val he) he hf hp hm
  exact ⟨hm.twist (neg_one_pow_eq_or ℤ p) (neg_one_pow_eq_or ℤ q),F,u,hu,hw⟩

theorem twist (hv : (lines d xs).has t v) :
    (lines d xs).has (χ.twist t) (linearTwist ((-1)^p) ((-1)^q) v) := by
  apply line_reading d xs
  · exact fun y ↦ χ.cont.smul (hv.1.1 y)
  · exact PolynomialImage.twist_admits hv.1.2.1 continuous_subtypeVal χ
  · exact orbit d xs h χ p q he hv.2

omit h he in
theorem law (e : S.cycles = lines d xs) : CharacterLaw S where
  det ho γ hg := by
    intro Y _ _ _ _ u w hw
    rw [e] at hw ⊢
    simpa only [pow_one] using twist d xs ho γ 1 1
      (fun k ↦ (hg k).trans (Characters.native_det S k).symm) hw
  grade ho γ hg := by
    intro Y _ _ _ _ u w hw
    rw [e] at hw ⊢
    simpa only [pow_zero,pow_one] using twist d xs ho γ 0 1
      (fun k ↦ (hg k).trans (Characters.native_grade S k).symm) hw

end BMSZ.Theory.GoodCharacter
