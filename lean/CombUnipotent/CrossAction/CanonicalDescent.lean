import CombUnipotent.CrossAction.CanonicalSpan
import CombUnipotent.CrossAction.CanonicalFromFactors

/-! # One-column and two-column descent tests for integral generation -/

noncomputable section

namespace BMSZ.Counting.CrossAction
open Module Finset
open scoped Classical TensorProduct LaurentPolynomial

namespace Canonical

open Table

variable {A I : Type} [Fintype A] {H : I → A → A → Ring} {U : Set A}

theorem Reached.separate {x y : A → Ring} (hx : Reached H U x) (hy : Reached H U y)
    {i j : A} (det : y j * x i - x j * y i ≠ 0)
    (lower : ∀ z, x z ≠ 0 ∨ y z ≠ 0 → z ≠ i → z ≠ j → Reached H U (seed z)) :
    Reached H U (seed i) := by
  apply ((hx.scale (y j)).sub (hy.scale (x j))).isolate det
  intro z hz hzi
  refine lower z ?_ hzi ?_
  · by_contra! h
    simp [h.1,h.2] at hz
  rintro rfl
  simp [mul_comm] at hz

/-- For a double ascent a single sum will not generally give either
summand. Two moves with independent leading rows suffice. -/
inductive Descends (H : I → A → A → Ring) (U : Set A) (d : A → ℕ) (i : A) : Prop
  | initial (hi : i ∈ U)
  | single (s : I) (a : A) (ha : d a < d i) (pivot : H s a i ≠ 0)
      (low : ∀ z, H s a z ≠ 0 → z ≠ i → d z < d i)
  | double (s t : I) (a b j : A) (ha : d a < d i) (hb : d b < d i)
      (det : H t b j * H s a i - H s a j * H t b i ≠ 0)
      (low : ∀ z, H s a z ≠ 0 ∨ H t b z ≠ 0 → z ≠ i → z ≠ j → d z < d i)

theorem Descends.reached {d : A → ℕ} (h : ∀ i, Descends H U d i)
    (i : A) : Reached H U (seed i) := by
  induction i using (measure d).wf.induction with
  | h i ih =>
    have below (s : I) (a : A) (ha : d a < d i) : Reached H U (H s a) := by
      rw [← act_on_seed (H s) a]
      exact .move _ (ih a ha)
    cases h i with
    | initial hi => exact .start i hi
    | single s a ha pivot low =>
      exact (below s a ha).isolate pivot fun z hz e ↦ ih z (low _ hz e)
    | double s t a b j ha hb det low =>
      exact (below s a ha).separate (below t b hb) det
        fun z hz e f ↦ ih z (low _ hz e f)

def Generation.ofDescent {b : Table A}
    (dual : ∀ s, b.SelfDual (H s)) (bottom : ∀ i ∈ U, b.rank i = 0)
    {d : A → ℕ} (h : ∀ i, Descends H U d i) : Generation b H where
  base := U
  fixed i hi := b.bottom (bottom i hi)
  moves := dual
  complete := Descends.reached h

end Canonical

end BMSZ.Counting.CrossAction
