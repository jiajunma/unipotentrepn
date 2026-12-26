import CombUnipotent.Specht.RowInvariants
import CombUnipotent.Specht.Outer
import CombUnipotent.Specht.TypeA

/-! # The two-factor rule for type A in (7.7) and its use at fixed signature -/

noncomputable section

namespace BMSZ.Counting.Labels
open Equiv SignedPerm Roots OAI.Saxl Finset
open scoped Classical
variable {P Q : YoungDiagram} {n m : ℕ}

open Wreath Orbit TypeA
variable {R S : YoungDiagram}

/-- The b-value before the final sign twist, indexed by the shape after twisting. -/
def beforeSign (P : YoungDiagram) := rowMoment P.transpose

def pairRow (s : Tableau n P) (t : Tableau m Q) (u : Tableau n R) (v : Tableau m S) :=
  inducedMultiplicity
    ((columnGroup (transposeTableau s)).subtype.prodMap (columnGroup (transposeTableau t)).subtype)
    (pairChar 1 1) (outer (spechtRep u) (spechtRep v))

theorem pairRow_eq (s : Tableau n P) (t : Tableau m Q) (u : Tableau n R) (v : Tableau m S) :
    pairRow s t u v = rowMult s u * rowMult t v := outer_mult _ _ _ _ _ _

theorem pair_minimal (s : Tableau n P) (t : Tableau m Q) (u : Tableau n R) (v : Tableau m S)
    (h : 0 < pairRow s t u v) :
    beforeSign P + beforeSign Q ≤ beforeSign R + beforeSign S ∧
      (beforeSign P + beforeSign Q = beforeSign R + beforeSign S → R = P ∧ S = Q) := by
  rw [pairRow_eq] at h
  obtain ⟨hb,he⟩ := row_bound s u (Nat.pos_of_ne_zero (left_ne_zero_of_mul h.ne'))
  obtain ⟨hg,hf⟩ := row_bound t v (Nat.pos_of_ne_zero (right_ne_zero_of_mul h.ne'))
  unfold beforeSign
  exact ⟨by omega,fun _ ↦ ⟨(he (by omega)).symm,(hf (by omega)).symm⟩⟩

def truncated (s : Tableau n P) (t : Tableau m Q) (u : Tableau n R) (v : Tableau m S) :=
  if beforeSign R + beforeSign S = beforeSign P + beforeSign Q then pairRow s t u v else 0

/-- Even a single truncation on total degree gives the singleton in (7.7). -/
theorem eq_7_7_label (s : Tableau n P) (t : Tableau m Q) (u : Tableau n R) (v : Tableau m S) :
    truncated s t u v = if R = P ∧ S = Q then 1 else 0 := by
  by_cases h : R = P ∧ S = Q
  · obtain ⟨rfl,rfl⟩ := h
    simp [truncated,pairRow_eq,row_one]
  rw [ite_eq_right h,truncated]
  split
  · next he =>
    by_contra! hp
    exact h ((pair_minimal s t u v (Nat.pos_of_ne_zero hp)).2 he.symm)
  rfl

/-- The summand in (7.2) as a function of the two Specht labels. -/
def coefficient (s : Tableau n P) (t : Tableau m Q) (R S : YoungDiagram) :=
  if h : R.card = n ∧ S.card = m then
    truncated s t (canonicalTableau R h.1) (canonicalTableau S h.2) else 0

theorem sum_cell (s : Tableau n P) (t : Tableau m Q) (f : YoungDiagram → YoungDiagram → ℕ) :
    ∑ R ∈ Pieri.level n, ∑ S ∈ Pieri.level m, coefficient s t R S * f R S = f P Q := by
  have hp : P.card = n := by simpa using Fintype.card_congr s.symm
  have hq : Q.card = m := by simpa using Fintype.card_congr t.symm
  have he (R S) : coefficient s t R S = if R = P ∧ S = Q then 1 else 0 := by
    unfold coefficient
    split
    · exact eq_7_7_label _ _ _ _
    · next hn =>
      rw [ite_eq_right]
      exact fun ⟨hr,hs⟩ ↦ hn ⟨hr ▸ hp,hs ▸ hq⟩
  simp only [he,ite_mul,one_mul,zero_mul,ite_and]
  simp [Pieri.mem_level,hp,hq]

open Matching
variable {xs : DualPart}

def cellSum (P Q : YoungDiagram) (f : YoungDiagram → YoungDiagram → ℕ) :=
  ∑ R ∈ Pieri.level P.card, ∑ S ∈ Pieri.level Q.card,
    coefficient (rows (arranged (canonicalTableau P rfl)))
      (rows (arranged (canonicalTableau Q rfl))) R S * f R S

theorem cellSum_eq (P Q : YoungDiagram) (f : YoungDiagram → YoungDiagram → ℕ) :
    cellSum P Q f = f P Q := sum_cell _ _ _

theorem real_sum (hs : xs.SortedGE) (p : ℕ) :
    cellSum (diagram (other xs p) (other_sorted hs p))
      (diagram (parityRows xs p) (parityRows_sorted hs p))
      (fun R S ↦ Nat.card (RealTerms S) * Nat.card (RealTerms R)) =
    Nat.card (AR (diagram xs hs)) := (cellSum_eq _ _ _).trans (real_product hs p)

theorem quaternionic_sum (hs : xs.SortedGE) (p : ℕ) :
    cellSum (diagram (other xs p) (other_sorted hs p))
      (diagram (parityRows xs p) (parityRows_sorted hs p))
      (fun R S ↦ coreDim true S * coreDim true R) =
    Nat.card (AH (diagram xs hs)) := (cellSum_eq _ _ _).trans (quaternionic_product hs p)

theorem unitary_sum (hs : xs.SortedGE) (hp : ∀ k ∈ xs, 0 < k) (cv : Bool) (pq : Signs) :
    let p := required cv xs
    let m := (other xs p).sum / 2
    cellSum (diagram (other xs p) (other_sorted hs p))
      (diagram (parityRows xs p) (parityRows_sorted hs p))
      (fun R S ↦ if m ≤ pq.1 ∧ m ≤ pq.2 then
        coreDim false R * Nat.card (UnitaryAt S (residual pq m)) else 0) =
    (unitaryList cv xs pq).length := (cellSum_eq _ _ _).trans (unitary_product hs hp cv pq)

end BMSZ.Counting.Labels
