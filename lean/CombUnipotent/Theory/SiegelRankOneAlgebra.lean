import CombUnipotent.Theory.SiegelCharacterEndpoint

/-! # The two rank-one extremal directions for Lemma 7.9(d) -/

noncomputable section

namespace BMSZ.Theory.SiegelRankOne
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module

variable {K V W : Type} {χ : K → ℂ} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

/-- The sign of a direction. The positive direction uses the raising operator. -/
def sign (b : Bool) : ℤ := if b then 1 else -1

def degree (b : Bool) (n : ℕ) : ℤ := sign b * (n+1)

/-- The compact action and the two noncompact root vectors on a Harish-Chandra
module. The compact generator acts by twice the determinant exponent. -/
structure Algebra (χ : K → ℂ) (V : Type) [AddCommGroup V] [Module ℂ V] where
  act : K → End ℂ V
  step : Bool → End ℂ V
  shift : ∀ (b : Bool) (d : ℤ) (v : V), (∀ k, act k v = χ k ^ d • v) →
    ∀ k, act k (step b v) = χ k ^ (d + sign b) • step b v
  bracket : ∀ (d : ℤ) (v : V), (∀ k, act k v = χ k ^ d • v) →
    step true (step false v) - step false (step true v) = (2 * (d : ℂ)) • v

namespace Algebra
variable (A : Algebra χ V)

def Weight (d : ℤ) (v : V) : Prop := ∀ k, A.act k v = χ k ^ d • v

def h : End ℂ V := (A.step true).comp (A.step false) - (A.step false).comp (A.step true)

theorem independent {I : Type} (d : I → ℤ) (hd : Function.Injective d)
    (x : I → V) (hx : ∀ i, A.Weight (d i) (x i)) (hn : ∀ i, x i ≠ 0) :
    LinearIndependent ℂ x := by
  apply A.h.eigenvectors_linearIndependent' (fun i ↦ 2 * (d i : ℂ))
  · intro i j hij
    apply hd
    exact_mod_cast mul_left_cancel₀ (show (2:ℂ) ≠ 0 by norm_num) hij
  · intro i
    exact ⟨End.mem_eigenspace_iff.mpr (A.bracket _ _ (hx i)),hn i⟩

def Simple : Prop :=
  ∀ S : Submodule ℂ V, (∀ k v, v ∈ S → A.act k v ∈ S) →
    (∀ b v, v ∈ S → A.step b v ∈ S) → S ≠ ⊥ → S = ⊤

/-- An extremal vector is a nonzero determinant vector killed in the
opposite direction. No assumption concerns its higher translates. -/
structure Extremal (b : Bool) (v : V) : Prop where
  nonzero : v ≠ 0
  weight : A.Weight (sign b) v
  killed : A.step (!b) v = 0

def string (b : Bool) (v : V) (n : ℕ) : V := (A.step b ^ n) v

theorem initial (b : Bool) (v : V) : A.string b v 0 = v := by simp [string]

theorem next (b : Bool) (v : V) (n : ℕ) :
    A.string b v (n+1) = A.step b (A.string b v n) := by
  simp [string,pow_succ']

variable {A} {b : Bool} {v : V} (e : A.Extremal b v)

include e
theorem grade (n : ℕ) : A.Weight (degree b n) (A.string b v n) := by
  induction n with
  | zero => simpa [degree,initial] using e.weight
  | succ n ih =>
    rw [next,show degree b (n+1) = degree b n + sign b by unfold degree; push_cast; ring]
    exact A.shift _ _ _ ih

theorem commute (n : ℕ) :
    A.step (!b) (A.step b (A.string b v n)) =
      A.step b (A.step (!b) (A.string b v n)) -
        (2 * ((n:ℂ) + 1)) • A.string b v n := by
  have hb := A.bracket _ _ (grade e n)
  cases b
  · simp [degree,sign] at hb ⊢
    rw [show 2 * (-1 + -(n:ℂ)) = -(2 * ((n:ℂ) + 1)) by ring,neg_smul] at hb
    exact (sub_eq_iff_eq_add.mp hb).trans (by rw [sub_eq_add_neg,add_comm])
  · simp [degree,sign] at hb ⊢
    exact (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (sub_eq_iff_eq_add.mp hb).symm))

theorem opposite (n : ℕ) :
    A.step (!b) (A.string b v (n+1)) =
      (-((n:ℂ) + 1) * (n + 2)) • A.string b v n := by
  induction n with
  | zero =>
    rw [next,commute e,initial,e.killed,map_zero,zero_sub]
    rw [← neg_smul]
    congr 1
    norm_num
  | succ n ih =>
    rw [next _ _ _ (n+1),commute e,ih,map_smul,← next,← sub_smul]
    congr 1
    push_cast
    ring

theorem nonzero (n : ℕ) : A.string b v n ≠ 0 := by
  induction n with
  | zero => exact (A.initial b v).symm ▸ e.nonzero
  | succ n ih =>
    intro he
    have hh := opposite e n
    rw [he,map_zero] at hh
    exact smul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast Nat.succ_ne_zero n))
      (by exact_mod_cast (show n + 2 ≠ 0 by omega))) ih hh.symm

end Algebra

end BMSZ.Theory.SiegelRankOne
