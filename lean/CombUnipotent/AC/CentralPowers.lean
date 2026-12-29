import CombUnipotent.AC.SaturationWords

/-! # Levels in the saturation of a central parameter -/

noncomputable section

namespace BMSZ.AC.Saturation
open Module

variable {B : Type} [Ring B] (H : Ideal B) [H.IsTwoSided]

/-- A central parameter which can be cancelled. No commutativity of B. -/
structure Parameter (B : Type) [Ring B] where
  t : B
  central : ∀ x, Commute t x
  regular : Function.Injective fun x : B ↦ t*x

namespace Parameter
variable (z : Parameter B)

/-- The two-sided ideal tⁿB. -/
def power (n : ℕ) : Ideal B where
  carrier := {x | ∃ y, z.t^n * y = x}
  zero_mem' := ⟨0,mul_zero _⟩
  add_mem' := by
    rintro x y ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨a+b,mul_add _ _ _⟩
  smul_mem' := by
    rintro b x ⟨y,rfl⟩
    exact ⟨b*y,by rw [← mul_assoc,((z.central b).pow_left n).eq,mul_assoc]; rfl⟩

instance power_two_sided (n : ℕ) : (z.power n).IsTwoSided where
  mul_mem_of_left b := by
    rintro ⟨a,rfl⟩
    exact ⟨a*b,(mul_assoc _ _ _).symm⟩

theorem power_mem (n : ℕ) (x : B) : z.t^n * x ∈ z.power n := ⟨x,rfl⟩

theorem power_sub (n : ℕ) : z.power (n+1) ≤ z.power n := by
  rintro _ ⟨x,rfl⟩
  exact ⟨z.t*x,by rw [pow_succ,mul_assoc]⟩

theorem power_step (n : ℕ) (x : B) :
    z.t*x ∈ z.power (n+1) ↔ x ∈ z.power n := by
  constructor
  · rintro ⟨a,ha⟩
    rw [pow_succ',mul_assoc] at ha
    exact ⟨a,z.regular ha⟩
  rintro ⟨a,rfl⟩
  exact ⟨a,by rw [pow_succ',mul_assoc]⟩

/-- Gₙ consists of elements carried into tⁿB by every sufficiently long H-word. -/
def level (n : ℕ) : Ideal B := sat H (z.power n)

instance level_two_sided (n : ℕ) : (z.level H n).IsTwoSided :=
  sat_two_sided H (z.power n)

theorem in_level (n : ℕ) (x : B) : z.t^n * x ∈ z.level H n :=
  le_sat H _ (z.power_mem n x)

theorem level_zero (x : B) : x ∈ z.level H 0 := by
  simpa only [pow_zero,one_mul] using z.in_level H 0 x

theorem decreasing (n : ℕ) : z.level H (n+1) ≤ z.level H n :=
  sat_mono H (z.power_sub n)

theorem shifted (n : ℕ) (x : B) :
    z.t*x ∈ z.level H (n+1) ↔ x ∈ z.level H n := by
  have aux (m : ℕ) (y : B) :
      z.t*y ∈ words H (z.power (n+1)) m ↔ y ∈ words H (z.power n) m := by
    induction m generalizing y with
    | zero => exact z.power_step n y
    | succ m ih =>
      rw [words_succ,words_succ]
      apply forall_congr'
      intro a
      rw [← mul_assoc,← (z.central a).eq,mul_assoc,ih]
  exact exists_congr fun m ↦ aux m x

theorem shifted_pow (m n : ℕ) (x : B) :
    z.t^m*x ∈ z.level H (m+n) ↔ x ∈ z.level H n := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ',mul_assoc,Nat.succ_add,z.shifted H,ih]

variable [IsNoetherianRing B]

theorem product {m n : ℕ} {x y : B} (hx : x ∈ z.level H m) (hy : y ∈ z.level H n) :
    x*y ∈ z.level H (m+n) := by
  refine sat_induction H (z.power m) (fun a ↦ a*y ∈ z.level H (m+n)) ?_ ?_ hx
  · rintro _ ⟨a,rfl⟩
    rw [mul_assoc,z.shifted_pow H]
    exact (z.level H n).mul_mem_left a hy
  intro a h
  apply of_step_sat
  intro b hb
  rw [← mul_assoc]
  exact h b hb

theorem level_pow {x : B} (hx : x ∈ z.level H 1) (n : ℕ) : x^n ∈ z.level H n := by
  induction n with
  | zero => exact z.level_zero H _
  | succ n ih =>
    rw [pow_succ]
    exact z.product H ih hx

end Parameter

end BMSZ.AC.Saturation
