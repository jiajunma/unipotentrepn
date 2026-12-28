import CombUnipotent.Theory.SiegelCongruenceColumns

/-! # Realizing dominant half-weights and translating by the determinant -/

noncomputable section

namespace BMSZ.Theory.SiegelCongruence
open MvPolynomial
open scoped Classical ComplexConjugate
open GoodIntegral.OscillatorChoice.Rallis
open Fischer
open Fischer.Skew (basic opposite_basic opposite_plus field_basic field_plus
  row field_row opposite_row Entries Joint score score_single score_add
  Lead lead cut exclusion detected advance degree degree_eq scalar combine)
open SiegelSymmetric
open SiegelJacobi (entry entry_diag entry_swap minor minor_eq minors)
open Skew.Compact (column Adjacent liftWeight under recover strip shift_exists)

variable {n : ℕ} {x y : Fin n → ℤ} {p q : Poly (Slot (Fin n))}

theorem build (h : Antitone x) (m : ℕ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ m) :
    ∃ p, Model p x := by
  induction m generalizing x with
  | zero =>
    have he : x = 0 := by
      funext i
      exact le_antisymm (by simpa using (hx i).2) (hx i).1
    exact he.symm ▸ ⟨1,Model.unit⟩
  | succ m ih =>
    obtain ⟨j,hj,he⟩ := strip h (fun i ↦ (hx i).1)
    have h₁ : Antitone (fun i ↦ max (x i - 1) 0) :=
      fun _ _ hi ↦ max_le_max (sub_le_sub_right (h hi) _) le_rfl
    obtain ⟨p,hp⟩ := ih h₁ (fun i ↦ by have := hx i; omega)
    exact ⟨_,he ▸ hp.extend hj⟩

variable {a : ℤ}

theorem shifted (h : Model p (liftWeight x a)) :
    Model (minor n n * p) (liftWeight x (a+1)) := by
  have he : liftWeight x (a+1) = column n n + liftWeight x a := by
    funext i
    simp only [liftWeight,Pi.add_apply,column,ite_eq_left i.isLt]
    omega
  rw [he]
  exact h.extend le_rfl

theorem representative (h : Antitone x) : ∃ a p, Model p (liftWeight x a) := by
  let a : ℤ := ∑ i, |x i|
  have ha (i : Fin n) : |x i| ≤ a :=
    Finset.single_le_sum (f := fun j ↦ |x j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
  have ht : Antitone (liftWeight x a) := fun _ _ he ↦ add_le_add_left (h he) a
  refine ⟨a,build ht (2*a).toNat (fun i ↦ ?_)⟩
  have h₁ := (abs_le.mp (ha i)).1
  have h₂ := (abs_le.mp (ha i)).2
  rw [liftWeight]
  omega

theorem proportional (hp : Model p x) (hq : Model q x) : ∃ c : ℂ, q = c • p :=
  SiegelSymmetric.unique hp.highest hq.highest hp.ne

end BMSZ.Theory.SiegelCongruence
