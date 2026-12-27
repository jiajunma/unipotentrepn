import CombUnipotent.CrossAction.CanonicalOperators

/-! # Reduction of bar compatibility to self-dual standard moves and initial vectors -/

noncomputable section

namespace BMSZ.Counting.CrossAction
open Module Finset
open scoped Classical TensorProduct LaurentPolynomial

namespace Canonical

open LaurentPolynomial (invert)
open Table

variable {A B I : Type} [Fintype A] [Fintype B]

/-- Closure of the initial parameters under the integral moves.
Saturation allows division by a nonzero factor when the result
still has Laurent integral coordinates. -/
inductive Reached (H : I → A → A → Ring) (base : Set A) : (A → Ring) → Prop where
  | zero : Reached H base 0
  | start (i : A) : i ∈ base → Reached H base (seed i)
  | add {x y} : Reached H base x → Reached H base y → Reached H base (x+y)
  | scale (c : Ring) {x} : Reached H base x → Reached H base (c • x)
  | cancel (c : Ring) {x} : c ≠ 0 → Reached H base (c • x) → Reached H base x
  | move (i : I) {x} : Reached H base x → Reached H base (act (H i) x)

/-- For example the moves can be the normalized Hecke generators
$v^{-1}(T_s+1)$. Only their standard columns are compared. -/
structure Moves (I : Type) (m : A ↪ B) (b : Table A) (t : Table B) where
  base : Set A
  H : I → A → A → Ring
  K : I → B → B → Ring
  initial : ∀ i ∈ base, place m (b.B i) = t.B (m i)
  columns : ∀ s i, place m (H s i) = K s (m i)
  left : ∀ i x, b.bar (act (H i) x) = act (H i) (b.bar x)
  right : ∀ i x, t.bar (act (K i) x) = act (K i) (t.bar x)
  complete : ∀ i, Reached H base (seed i)

namespace Moves
variable {m : A ↪ B} {b : Table A} {t : Table B} (d : Moves I m b t)

theorem on_reached {x} (hx : Reached d.H d.base x) :
    place m (b.bar x) = t.bar (place m x) := by
  induction hx with
  | zero =>
    have hz : place m 0 = 0 := place_ext m _ _ (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    rw [b.bar_zero,hz,t.bar_zero]
  | start i hi => rw [b.bar_seed,place_seed,t.bar_seed,d.initial i hi]
  | add _ _ h k => rw [b.add,place_add,place_add,t.add,h,k]
  | scale c _ h => rw [b.bar_smul,place_smul,place_smul,t.bar_smul,h]
  | cancel c hc _ h =>
    rw [b.bar_smul,place_smul,place_smul,t.bar_smul] at h
    ext j : 1
    have e := congrFun h j
    simp only [Pi.smul_apply,smul_eq_mul] at e
    exact mul_left_cancel₀ ((map_ne_zero_iff invert invert.injective).mpr hc) e
  | move i _ h =>
    rw [d.left,place_act (d.columns i),place_act (d.columns i),d.right,h]

include d in
theorem preserves : Preserves m b t :=
  b.preserves_of_seeds fun i ↦ d.on_reached (d.complete i)

end Moves

end Canonical

end BMSZ.Counting.CrossAction
