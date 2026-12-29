import CombUnipotent.AC.StableLayers
import CombUnipotent.AC.SeparatedLevels

/-! # Projection to homogeneous parts of the saturation filtration -/

noncomputable section

namespace BMSZ.AC.Saturation
open Module

variable {B : Type} [Ring B] {H : Ideal B} [H.IsTwoSided]
  {z : Parameter B}


/-- Only the indicated facts about homogeneous components are used.
The compatibility with H means that the open complement comes from a
homogeneous ideal in the special fibre. -/
structure Degrees (z : Parameter B) (H : Ideal B) where
  part : ℕ → B →+ B
  decompose : ∀ x, ∃ s : Finset ℕ, ∑ i ∈ s, part i x = x
  times : ∀ i d a x, part (i+d) (part i a * x) = part i a * part d x
  vanish : ∀ x, part 0 (z.t*x) = 0
  up : ∀ d x, part (d+1) (z.t*x) = z.t * part d x
  homogeneous : ∀ i a, a ∈ H → part i a ∈ H

namespace Degrees
variable (D : Degrees z H)

omit [H.IsTwoSided] in
theorem small (n d : ℕ) (x : B) (h : d < n) :
    D.part d (z.t^n*x) = 0 := by
  induction n generalizing d with
  | zero => omega
  | succ n ih =>
    rw [pow_succ',mul_assoc]
    cases d with
    | zero => exact D.vanish _
    | succ d => rw [D.up,ih d (by omega),mul_zero]

omit [H.IsTwoSided] in
theorem graded_power (n d : ℕ) {x : B} (h : x ∈ z.power n) :
    D.part d x ∈ z.power n := by
  obtain ⟨a,rfl⟩ := h
  induction n generalizing d with
  | zero => rw [pow_zero,one_mul]; exact ⟨D.part d a,by rw [pow_zero,one_mul]⟩
  | succ n ih =>
    rw [pow_succ',mul_assoc]
    cases d with
    | zero => rw [D.vanish]; exact (z.power _).zero_mem
    | succ d => rw [D.up,z.power_step]; exact ih d

theorem graded_level (n d : ℕ) {x : B} (h : x ∈ z.level H n) :
    D.part d x ∈ z.level H n := by
  obtain ⟨m,hm⟩ := h
  refine ⟨m,?_⟩
  induction m generalizing x d with
  | zero => exact D.graded_power n d hm
  | succ m ih =>
    rw [words_succ] at hm ⊢
    intro a ha
    obtain ⟨s,hs⟩ := D.decompose a
    rw [← hs,Finset.sum_mul]
    apply Submodule.sum_mem
    intro i _
    rw [← D.times]
    exact ih _ (hm _ (D.homogeneous i a ha))

end Degrees

namespace Parameter
variable {r : ℕ} (h : z.Exhausts H r)

include h

/-- Above r the new term at distance n from r has a representative in tⁿB. -/
theorem approximate (n : ℕ) {x : B} (hx : x ∈ z.level H (r+n)) :
    ∃ a, x - z.t^n*a ∈ z.level H (r+n+1) := by
  induction n generalizing x with
  | zero =>
    refine ⟨x,?_⟩
    rw [pow_zero,one_mul,sub_self]
    exact (z.level H _).zero_mem
  | succ n ih =>
    obtain ⟨b,hb,he⟩ := h (r+n) (by omega) x hx
    obtain ⟨a,ha⟩ := ih hb
    refine ⟨a,?_⟩
    have ht := (z.shifted H (r+n+1) _).mpr ha
    rw [mul_sub] at ht
    rw [pow_succ',mul_assoc,← sub_add_sub_cancel x (z.t*b)]
    exact (z.level H _).add_mem he ht

/-- An element of Gᵣ₊₁ agrees modulo t with a member of any prescribed deeper level. -/
theorem deeper (m : ℕ) {x : B} (hx : x ∈ z.level H (r+1)) :
    ∃ y ∈ z.level H (r+m+1), x-y ∈ z.power 1 := by
  induction m with
  | zero => exact ⟨x,hx,by rw [sub_self]; exact (z.power 1).zero_mem⟩
  | succ m ih =>
    obtain ⟨y,hy,he⟩ := ih
    obtain ⟨a,_,ha⟩ := h (r+m) (by omega) y hy
    refine ⟨y-z.t*a,ha,?_⟩
    rw [sub_sub_eq_add_sub,add_sub_right_comm]
    exact (z.power 1).add_mem he ⟨a,by rw [pow_one]⟩

end Parameter

end BMSZ.AC.Saturation
