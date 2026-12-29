import CombUnipotent.Annihilator.StringEnters
import CombUnipotent.Annihilator.StringDescending
import CombUnipotent.Annihilator.StringRange

/-! # A primitive vector of negative rank one weight lies in the smaller Verma module
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.StringOperator
open Module
open scoped Classical

variable {A V W : Type} [Ring A] [Algebra ℂ A] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (d : A →ₐ[ℂ] End ℂ V) (e : A →ₐ[ℂ] End ℂ W)
    (f : V →ₗ[ℂ] W) (hf : ∀ a x, f (d a x) = e a (f x))

include hf in
theorem negative_entry (v : W) (hv : ∀ x, ∃ a, e a v = x) (a b h : A)
    (hn : ∀ t : A, ∃ k : ℕ, (fun z : A ↦ b*z-z*b)^[k] t = 0)
    (n : ℕ) (hi : e (b^n) v ∈ LinearMap.range f)
    (x : W) (μ : ℂ) (hm : ∀ i : ℕ, μ ≠ i)
    (hef : ∀ y, e a (e b y) = e b (e a y) + e h y)
    (hfb : ∀ y, e h (e b y) = e b (e h y) + (-2 : ℂ) • e b y)
    (he : e a x = 0) (hh : e h x = μ • x) :
    x ∈ LinearMap.range f := by
  obtain ⟨c,hc,hc'⟩ := negative_step _ _ _ _ _ hm hef hfb he hh
  obtain ⟨t,ht⟩ := hv x
  obtain ⟨j,r,hr⟩ := power_into e b hn v n t
  rw [ht, ← map_pow e b n] at hr
  apply string_descent _ _ x _ (range_stable d e f hf a) c hc hc' j
  rw [hr]
  exact range_stable d e f hf _ _ hi

end BMSZ.Counting.Continuation.AV.StringOperator
