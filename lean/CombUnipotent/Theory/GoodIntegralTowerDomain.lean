import CombUnipotent.Theory.GoodIntegralTowerOscillator

/-! # The product of the actual Haar measures and its arbitrary rectangular cutoffs -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.TowerBounds
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg MeasureTheory
open Analysis.QuotientDual Analysis.Heisenberg.TensorIdentification
open Analysis.CompletedTensor Analysis.StarExact Analysis.RootDensity
open scoped Classical ComplexConjugate

attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient Symplectic.Two.model_poly

open GoodAbsolute
open Filter Topology

open Analysis.ActualMargins

attribute [local instance] ClassicalGroup.σfinite

/-- One Haar factor per step. The scalar line uses a one point space.
The height of a point is the sum of its Cartan radii. -/
structure Domain (n : ℕ) where
  H : Type
  [meas : MeasurableSpace H]
  μ : Measure H
  [sigma : SigmaFinite μ]
  height : H → ℝ
  measurable : Measurable height
  nonneg : ∀ a, 0 ≤ height a
  window : List ℝ → Set H
  measurable_window : ∀ rs, MeasurableSet (window rs)
  contains : ∀ {r : ℝ} {rs : List ℝ}, rs.length = n → (∀ s ∈ rs, r ≤ s) →
    ∀ a, height a < r → a ∈ window rs

attribute [instance] Domain.meas Domain.sigma

namespace Domain

def origin : Domain 0 where
  H := Unit
  μ := Measure.dirac ()
  height := fun _ ↦ 0
  measurable := measurable_const
  nonneg _ := le_rfl
  window _ := Set.univ
  measurable_window _ := MeasurableSet.univ
  contains _ _ _ _ := Set.mem_univ _

variable {n : ℕ} (A : Stage) (X : Domain n)

def rect : List ℝ → Set (A.G × X.H)
  | [] => ∅
  | r :: rs => ball A r ×ˢ X.window rs

def extend : Domain (n+1) where
  H := A.G × X.H
  μ := A.dg.prod X.μ
  height a := radius A.toClassicalGroup a.1 + X.height a.2
  measurable := ((radius_continuous _).measurable.comp measurable_fst).add
    (X.measurable.comp measurable_snd)
  nonneg a := add_nonneg (mass_nonneg _) (X.nonneg _)
  window := rect A X
  measurable_window rs := by
    cases rs with
    | nil => exact MeasurableSet.empty
    | cons r rs => exact (measurable_ball A r).prod (X.measurable_window rs)
  contains := by
    intro r rs hr h a ha
    cases rs with
    | nil => simp at hr
    | cons s rs =>
      obtain ⟨hs,h'⟩ := List.forall_mem_cons.mp h
      have hu : 0 ≤ radius A.toClassicalGroup a.1 := mass_nonneg _
      exact ⟨(le_add_of_nonneg_right (X.nonneg a.2)).trans (ha.le.trans hs),
        X.contains (Nat.succ.inj hr) h' a.2 ((le_add_of_nonneg_left hu).trans_lt ha)⟩

end Domain

end BMSZ.Theory.GoodIntegral.TowerBounds
