import CombUnipotent.CountingProof.OrdinaryCount

/-! # Dense coefficient extraction for quaternionic symplectic groups -/

namespace Quaternionic
open BMSZ.Orbit (Signs)
open SignatureCounts.Dense

variable {n : ℕ}

def sumPoly (v : List Poly) := v.foldr plus []

theorem sumPoly_entry (v : List Poly) (p : ℕ) :
    (sumPoly v).getD p 0 = (v.map (fun a ↦ a.getD p 0)).sum := by
  induction v with
  | nil => simp [sumPoly]
  | cons a v ih =>
    change (plus a (sumPoly v)).getD p 0 = _
    rw [plus_entry,ih,List.map_cons,List.sum_cons]

def dense : {n : ℕ} → (Fin n → ℕ) → (Fin n → ℕ) → Poly
  | 0, _, _ => [1]
  | _+1, a, b =>
    let f := dense (drop a) (drop b)
    sumPoly (List.ofFn fun i : Fin (b 0 + 1 - a 0) ↦ pad (2*a 0 + 2*i.val) f)

def positive (a b : Fin n → ℕ) (r : Splits a b) :=
  ∑ i, (2*a i + 2*(r i).val)

theorem dense_entry (a b : Fin n → ℕ) (p : ℕ) :
    (dense a b).getD p 0 = ∑ r : Splits a b, if positive a b r = p then 1 else 0 := by
  induction n generalizing p with
  | zero =>
    rw [Fintype.sum_unique]
    cases p <;> simp [dense,positive]
  | succ n ih =>
    let e : Fin (b 0 + 1 - a 0) × Splits (drop a) (drop b) ≃ Splits a b :=
      Fin.consEquiv (fun i ↦ Fin (b i + 1 - a i))
    rw [dense,sumPoly_entry,List.map_ofFn,List.sum_ofFn,← e.sum_comp,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [Function.comp_apply]
    rw [pad_entry]
    have he (r : Splits (drop a) (drop b)) :
        positive a b (e (i,r)) = 2 * a 0 + 2 * i.val + positive (drop a) (drop b) r := by
      rw [positive,Fin.sum_univ_succ]
      rw [show e (i,r) = Fin.cons (α := fun j ↦ Fin (b j + 1 - a j)) i r from rfl]
      apply congrArg₂ Nat.add
      · rfl
      · apply Finset.sum_congr rfl
        intro j _
        rfl
    split
    · next hp =>
      rw [ih]
      apply Finset.sum_congr rfl
      intro r _
      rw [he]
      split_ifs <;> omega
    · next hp =>
      symm
      apply Finset.sum_eq_zero
      intro r _
      rw [he]
      split <;> omega

theorem sign_degree (t : Heights) (r : Splits t.a t.b) :
    (splitSign t r).1 + (splitSign t r).2 = 2 * sizeC t.a t.b := by
  simp only [splitSign,sizeC,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hi := (r i).isLt
  omega

def denseC (xs : DualPart) (z : Signs) :=
  let t := heights xs
  if z.1 + z.2 = 2 * sizeC t.a t.b then (dense t.a t.b).getD z.1 0 else 0

theorem countC_dense (xs : DualPart) (z : Signs) : countC xs z = denseC xs z := by
  dsimp only [countC,denseC]
  rw [Finset.card_filter]
  split
  · next hz =>
    rw [dense_entry]
    apply Finset.sum_congr rfl
    intro r _
    have hr := sign_degree (heights xs) r
    change _ = if (splitSign (heights xs) r).1 = z.1 then _ else _
    by_cases he : splitSign (heights xs) r = z
    · simp [he]
    · have hp : (splitSign (heights xs) r).1 ≠ z.1 := fun hp ↦ he (Prod.ext hp (by omega))
      simp [he,hp]
  · next hz =>
    apply Finset.sum_eq_zero
    intro r _
    split
    · next he => exact (hz (he ▸ sign_degree _ r)).elim
    · rfl

end Quaternionic
