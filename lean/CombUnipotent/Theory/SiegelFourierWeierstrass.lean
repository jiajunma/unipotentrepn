import CombUnipotent.Theory.SiegelFourierMoments

/-! # Stone-Weierstrass on the compact image of the determinant -/

noncomputable section

namespace BMSZ.Theory.SiegelFourier
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open ClassicalSpace Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open OrthogonalSum
open Analysis.SectionTen.Moment.Fock.Schrodinger
open Complex (I)

open MeasureTheory Topology Filter
variable {K : Type} [Group K] [TopologicalSpace K] (χ : K →* ℂ) (hχ : Continuous χ)
variable [CompactSpace K] [MeasurableSpace K] [OpensMeasurableSpace K]
  (μ : Measure K) [IsFiniteMeasure μ]

variable (hu : ∀ a, ‖χ a‖ = 1)

def onto : C(K,Set.range χ) := ⟨_,hχ.rangeFactorization⟩

include hu in
theorem stable (g : C(Set.range χ,ℂ)) :
    ∀ f ∈ moments χ hχ μ, g.comp (onto χ hχ) * f ∈ moments χ hχ μ := by
  let : CompactSpace (Set.range χ) := isCompact_iff_compactSpace.mp (isCompact_range hχ)
  induction g using ContinuousMap.induction_on_of_compact with
  | const c =>
    intro f hf
    exact (moments χ hχ μ).smul_mem c hf
  | id =>
    intro f hf
    have he : (ContinuousMap.restrict (Set.range χ) (.id ℂ)).comp (onto χ hχ) =
        mode χ hχ 1 := by
      apply ContinuousMap.ext
      intro a
      change χ a = χ a ^ (1 : ℤ)
      rw [zpow_one]
    rw [he]
    exact shift χ hχ μ f hf _
  | star_id =>
    intro f hf
    have he : (star (ContinuousMap.restrict (Set.range χ) (.id ℂ))).comp (onto χ hχ) =
        mode χ hχ (-1) := by
      apply ContinuousMap.ext
      intro a
      change conj (χ a) = χ a ^ (-1 : ℤ)
      rw [zpow_neg_one,Complex.inv_eq_conj (hu a)]
    rw [he]
    exact shift χ hχ μ f hf _
  | add g h ig ih =>
    intro f hf
    rw [show (g+h).comp (onto χ hχ) =
      g.comp (onto χ hχ) + h.comp (onto χ hχ) by rfl,add_mul]
    exact Submodule.add_mem _ (ig f hf) (ih f hf)
  | mul g h ig ih =>
    intro f hf
    rw [show (g*h).comp (onto χ hχ) =
      g.comp (onto χ hχ) * h.comp (onto χ hχ) by rfl,mul_assoc]
    exact ig _ (ih f hf)
  | frequently g hg =>
    intro f hf
    have hc : Continuous (fun u : C(Set.range χ,ℂ) ↦ u.comp (onto χ hχ)) :=
      ContinuousMap.continuous_of_continuous_uncurry _
        (continuous_fst.eval ((onto χ hχ).continuous.comp continuous_snd))
    exact (closed χ hχ μ).mem_of_frequently_of_tendsto
      (hg.mono (fun _ h ↦ h f hf)) ((hc.mul (continuous_const (y := f))).tendsto g)


include hχ hu in
theorem unique [μ.IsOpenPosMeasure] (f : C(K,ℂ))
    (hf : ∀ a b, χ a = χ b → f a = f b)
    (hz : ∀ m : ℤ, (∫ k, χ k ^ m * f k ∂μ) = 0) : f = 0 := by
  have hq : IsQuotientMap (onto χ hχ) :=
    hχ.rangeFactorization.isClosedMap.isQuotientMap hχ.rangeFactorization
      Set.rangeFactorization_surjective
  have he : Function.FactorsThrough (star f : C(K,ℂ)) (onto χ hχ) := by
    intro a b h
    exact congrArg (conj : ℂ → ℂ) (hf _ _ (congrArg Subtype.val h))
  have h := stable χ hχ μ hu (hq.lift (star f) he) f ((mem_moments ..).mpr hz)
  rw [hq.lift_comp,mul_comm] at h
  by_contra hn
  apply Cutoff.conj_pairing_ne_zero (dk := μ) hn
  have e := (mem_moments ..).mp h 0
  simp only [zpow_zero,one_mul] at e
  exact e

end BMSZ.Theory.SiegelFourier
