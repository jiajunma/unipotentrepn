import CombUnipotent.Orbit.Eigenflag.FiniteContraction
import Mathlib.RingTheory.Localization.Away.Basic

/-! # One scalar power clears the cokernel of a finite map -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open AdicCompletion

variable {A B : Type*} [CommRing A] [CommRing B]
  {f : A →+* B} {I : Ideal A} {n m : ℕ}

variable {J : Ideal B}

/-- A single power of s brings every element into the image. -/
def power_bound (f : A →+* B) (s : A) (n : ℕ) : Prop :=
  ∀ b, ∃ a, f a = f s ^ n * b

theorem uniform_power {s : A} (hf : f.Finite)
    (h : ∀ b, ∃ a n, f a = f s ^ n * b) : ∃ n, power_bound f s n := by
  let _ := f.toAlgebra
  have : Module.Finite A B := hf
  obtain ⟨u,hu⟩ := Module.Finite.fg_top (R := A) (M := B)
  choose a n hn using h
  let d := u.sup n
  refine ⟨d,fun b ↦ ?_⟩
  have hb : b ∈ Submodule.span A (u : Set B) := by rw [hu]; exact Submodule.mem_top
  induction hb using Submodule.span_induction with
  | mem b hmem =>
    have hbd : n b ≤ d := Finset.le_sup hmem
    refine ⟨s^(d-n b) * a b,?_⟩
    rw [map_mul,map_pow,hn,← mul_assoc,← pow_add,Nat.sub_add_cancel hbd]
  | zero => exact ⟨0,by rw [_root_.map_zero,mul_zero]⟩
  | add b c _ _ ih ik =>
    obtain ⟨x,hx⟩ := ih
    obtain ⟨y,hy⟩ := ik
    exact ⟨x+y,by rw [map_add,hx,hy,mul_add]⟩
  | smul t b _ ih =>
    obtain ⟨x,hx⟩ := ih
    refine ⟨t*x,?_⟩
    change f (t*x) = f s ^ d * (f t * b)
    rw [map_mul,hx,mul_left_comm]

theorem uniform_power_of_away (hf : f.Finite) (s : A)
    (h : Function.Surjective
      (IsLocalization.Away.map (Localization.Away s) (Localization.Away (f s)) f s)) :
    ∃ n, power_bound f s n :=
  uniform_power hf ((IsLocalization.Away.map_surjective_iff _ _ f s).mp h)

end BMSZ.Orbit.Eigenflag
