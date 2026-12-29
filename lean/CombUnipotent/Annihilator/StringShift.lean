import CombUnipotent.Annihilator.RootStringWeight
import Mathlib.Tactic.Ring

/-! # The change in weight along a root string
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.StringOperator
open Module
open scoped Classical

theorem weight_after_string {V : Type*} [AddCommGroup V] [Module ℂ V] (T E F : End ℂ V) (t a : ℂ) (up : ∀ z : V, T (E z) = E (T z) + a • E z) (down : ∀ z : V, T (F z) = F (T z) + (-a) • F z) (x : V) (hx : T x = t • x) (k m : ℕ) :
  T ((F ^ (k+m)) ((E ^ k) x)) = (t - (m : ℂ) * a) • ((F ^ (k+m)) ((E ^ k) x)) := by
  have hE : T ((E ^ k) x) = (t + (k : ℂ) * a) • ((E ^ k) x) :=
    string_weight T E t a up x hx k
  have hF := string_weight T F (t + (k : ℂ) * a) (-a) down ((E ^ k) x) hE (k + m)
  rw [hF]
  congr 1
  rw [Nat.cast_add]
  ring

end BMSZ.Counting.Continuation.AV.StringOperator
