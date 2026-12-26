import CombUnipotent.Symmetric.GoodOrbit

/-! # From translation and Cartan charts to the two type A counting formulas -/

noncomputable section

namespace BMSZ.Counting.Symmetric
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open JInduction Wreath.Source Continuation
open BMSZ.TypeA BMSZ.Orbit
variable {n m : ℕ} {P Q : YoungDiagram}
variable {xs : DualPart} {p : ℕ} {cv : Bool} {pq : Signs}
variable {U : Type}

variable {hs : xs.SortedGE}

theorem real_count {ρ : space hs p} {D : atPoint hs p ρ}
    (e : D.Translation U) (h : RealInput hs p ρ) :
    Nat.card U = Nat.card (AR (diagram xs hs)) :=
  (D.count e).trans (prop_7_4_real hs h)

theorem thm_2_12_real [Finite U] {ρ : space hs p} {D : atPoint hs p ρ}
    (e : D.Translation U) (h : RealInput hs p ρ)
    (ind : AR (diagram xs hs) → U) (vogan : Function.Injective ind) :
    Function.Bijective ind := TypeA.complete vogan (real_count e h).symm

theorem quaternionic_count {ρ : space hs p} {D : atPoint hs p ρ}
    (e : D.Translation U) (h : QuaternionicInput hs p ρ) :
    Nat.card U = Nat.card (AH (diagram xs hs)) :=
  (D.count e).trans (prop_7_4_quaternionic hs h)

theorem thm_2_12_quaternionic [Finite U] {ρ : space hs p} {D : atPoint hs p ρ}
    (e : D.Translation U) (h : QuaternionicInput hs p ρ)
    (ind : AH (diagram xs hs) → U) (vogan : Function.Injective ind) :
    Function.Bijective ind := TypeA.complete vogan (quaternionic_count e h).symm

variable {ρ : space hs (required cv xs)} {D : atPoint hs _ ρ}

theorem unitary_branch (e : D.Translation U) (h : UnitaryInput hs cv pq ρ) :
    Nat.card U = TypeA.branching cv xs hs pq :=
  (D.count e).trans ((coefficient_unitary hs h).trans (Matching.unitary_product_eq hs cv pq))

theorem unitary_count (e : D.Translation U) (h : UnitaryInput hs cv pq ρ)
    (hp : ∀ x ∈ xs, 0 < x) :
    Nat.card U = unitaryCount cv xs pq :=
  (unitary_branch e h).trans (branching_eq hs hp cv pq)

theorem thm_2_15 (e : D.Translation U) (h : UnitaryInput hs cv pq ρ)
    (hp : ∀ x ∈ xs, 0 < x) {g b : DualPart} (split : Split xs (required cv xs) g b) :
    Nat.card U = Nat.card (Shifted (diagram g split.sortedG) b.sum pq) :=
  (unitary_count e h hp).trans (TypeA.thm_2_15 hs hp split pq)

theorem no_parameters (e : D.Translation U) (h : UnitaryInput hs cv pq ρ)
    (hp : ∀ x ∈ xs, 0 < x) (bad : ¬∃ g b, Split xs (required cv xs) g b) :
    Nat.card U = 0 := (unitary_count e h hp).trans (no_split hs bad pq)

theorem eq_7_11 (e : D.Translation U) (h : UnitaryInput hs cv pq ρ)
    (hp : ∀ x ∈ xs, 0 < x) (hg : Good cv xs) :
    Nat.card U = Nat.card (UnitFixed (diagram xs hs) pq) ∧
    Nat.card U = Nat.card (SignFixed (diagram xs hs) pq) := by
  have hk := unitary_count e h hp
  rw [unitaryCount,unitary_good hs hg,TypeA.goodCount hs hp] at hk
  exact ⟨hk,hk.trans (TypeA.eq_7_11 _ _)⟩

theorem real_product {σ : space hs p} {A : atPoint hs p σ}
    (e : A.Translation U) (h : RealInput hs p σ) :
    Nat.card U = ∏ i ∈ range (first xs), (xs.count (i+1) + 1) :=
  (real_count e h).trans (eq_7_8 hs le_rfl)

theorem quaternionic_test {σ : space hs p} {A : atPoint hs p σ}
    (e : A.Translation U) (h : QuaternionicInput hs p σ) :
    Nat.card U = if ∀ x ∈ xs, x % 2 = 0 then 1 else 0 :=
  (quaternionic_count e h).trans (eq_7_9 hs)

theorem unitary_test [Finite U] [Nonempty U] (e : D.Translation U)
    (h : UnitaryInput hs cv pq ρ) (hp : ∀ x ∈ xs, 0 < x) :
    fits xs cv pq ∧ TypeA.Paired xs (required cv xs) :=
  lemma_7_6 hs hp h ((D.count e).symm.trans_ne Nat.card_pos.ne')

end BMSZ.Counting.Symmetric
