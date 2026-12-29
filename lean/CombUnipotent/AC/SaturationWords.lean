import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Ideal.Basic

/-! # Saturation by products in a noncommutative two-sided ideal -/

noncomputable section

namespace BMSZ.AC.Saturation
open Module

variable {B : Type} [Ring B] (H : Ideal B) [H.IsTwoSided]

/-- The left ideal of elements sent into L by one letter from H. -/
def step (L : Ideal B) : Ideal B where
  carrier := {x | ∀ h ∈ H, h*x ∈ L}
  zero_mem' := fun h _ ↦ by rw [mul_zero]; exact L.zero_mem
  add_mem' := fun hx hy h hh ↦ by rw [mul_add]; exact L.add_mem (hx h hh) (hy h hh)
  smul_mem' := fun b x hx h hh ↦ by
    change h * (b*x) ∈ L
    rw [← mul_assoc]
    exact hx (h*b) (H.mul_mem_right b hh)

/-- Membership uses every product of exactly m letters from H, in order. -/
def words (L : Ideal B) : ℕ → Ideal B
  | 0 => L
  | m+1 => step H (words L m)

theorem words_succ (L : Ideal B) (m : ℕ) (x : B) :
    x ∈ words H L (m+1) ↔ ∀ h ∈ H, h*x ∈ words H L m := Iff.rfl

theorem more (L : Ideal B) : Monotone (words H L) := by
  apply monotone_nat_of_le_succ
  intro m x hx
  exact (words_succ H L m x).mpr fun h _ ↦ (words H L m).mul_mem_left h hx

theorem words_mono {L K : Ideal B} (h : L ≤ K) (m : ℕ) : words H L m ≤ words H K m := by
  induction m with
  | zero => exact h
  | succ m ih =>
    intro x hx
    rw [words_succ] at hx ⊢
    exact fun a ha ↦ ih (hx a ha)

theorem words_right (L : Ideal B) [L.IsTwoSided] {m : ℕ} {x : B}
    (hx : x ∈ words H L m) (b : B) : x*b ∈ words H L m := by
  induction m generalizing x with
  | zero => exact L.mul_mem_right b hx
  | succ m ih =>
    rw [words_succ] at hx ⊢
    intro h hh
    rw [← mul_assoc]
    exact ih (hx h hh)

def sat (L : Ideal B) : Ideal B where
  carrier := {x | ∃ m, x ∈ words H L m}
  zero_mem' := ⟨0,L.zero_mem⟩
  add_mem' := by
    rintro x y ⟨m,hx⟩ ⟨n,hy⟩
    exact ⟨max m n,(words H L _).add_mem (more H L (le_max_left _ _) hx)
      (more H L (le_max_right _ _) hy)⟩
  smul_mem' := by
    rintro b x ⟨m,hx⟩
    exact ⟨m,(words H L m).mul_mem_left b hx⟩

instance sat_two_sided (L : Ideal B) [L.IsTwoSided] : (sat H L).IsTwoSided where
  mul_mem_of_left b := by
    rintro ⟨m,hx⟩
    exact ⟨m,words_right H L hx b⟩

theorem le_sat (L : Ideal B) : L ≤ sat H L := fun _ hx ↦ ⟨0,hx⟩

theorem sat_mono {L K : Ideal B} (h : L ≤ K) : sat H L ≤ sat H K := by
  rintro _ ⟨m,hx⟩
  exact ⟨m,words_mono H h m hx⟩

variable [IsNoetherianRing B]

/-- One uniform exponent works for the whole saturated ideal at a fixed level. -/
theorem uniform (L : Ideal B) : ∃ m, sat H L = words H L m := by
  let f : ℕ →o Submodule B B := ⟨words H L,more H L⟩
  obtain ⟨m,hm⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance f
  refine ⟨m,le_antisymm ?_ (fun _ hx ↦ ⟨m,hx⟩)⟩
  rintro x ⟨n,hx⟩
  change x ∈ f m
  rw [hm (max m n) (le_max_left _ _)]
  exact more H L (le_max_right _ _) hx

theorem of_step_sat (L : Ideal B) {x : B} (h : ∀ a ∈ H, a*x ∈ sat H L) : x ∈ sat H L := by
  obtain ⟨m,hm⟩ := uniform H L
  rw [hm] at h
  exact ⟨m+1,(words_succ H L m x).mpr h⟩

omit [IsNoetherianRing B] in
theorem sat_induction (L : Ideal B) (P : B → Prop)
    (h₀ : ∀ x ∈ L, P x) (hs : ∀ x, (∀ a ∈ H, P (a*x)) → P x)
    {x : B} (hx : x ∈ sat H L) : P x := by
  obtain ⟨m,hm⟩ := hx
  induction m generalizing x with
  | zero => exact h₀ x hm
  | succ m ih =>
    exact hs x fun a ha ↦ ih ((words_succ H L m x).mp hm a ha)

end BMSZ.AC.Saturation
