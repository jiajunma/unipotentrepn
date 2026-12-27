import CombUnipotent.CountingProof.PaperFamily
import CombUnipotent.CountingProof.Standalone

/-! # The B convention in combunipotent/drc.py

Lines 907–915 read one ordered signature for each untagged diagram.
Both labels of (2.17) occur in the full count, with precisely one
even first coordinate for each painting.
-/

namespace BMSZ.Counting.LegacyTag
open DualPart Orbit SignatureCounts Cells Pieri

variable {P Q : YoungDiagram} {z : Signs} {xs : DualPart} {w : PPSet}

/-- Ordinary B has the same two alphabets for both tags. -/
abbrev Diagram (P Q : YoungDiagram) := Cells.Ordinary .Bplus P Q

def base (a : Diagram P Q) : Signs :=
  (a.count .dot + 2*a.count .r + a.count .c + a.count .d,
   a.count .dot + 2*a.count .s + a.count .c + a.count .d)

def gpFormB (a : Diagram P Q) : Signs :=
  let u := base a
  if u.1 % 2 = 1 then (u.1+1,u.2) else (u.1,u.2+1)

theorem plus (a : Diagram P Q) :
    weight (γ := .Bplus) a = ((base a).1+1,(base a).2) := rfl

theorem minus (a : Diagram P Q) :
    weight (γ := .Bminus) a = ((base a).1,(base a).2+1) := rfl

theorem gpFormB_even (a : Diagram P Q) :
    (gpFormB a).1 % 2 = 0 ∧ (gpFormB a).2 % 2 = 1 := by
  by_cases he : (base a).1 % 2 = 1 <;>
    simp only [gpFormB,he,ite_true,ite_false] <;> simp only [base] at * <;> omega

theorem gpFormB_plus_iff (a : Diagram P Q) :
    gpFormB a = weight (γ := .Bplus) a ↔ (base a).1 % 2 = 1 := by
  rw [plus]
  constructor
  · intro he
    have h := (gpFormB_even a).1
    rw [he] at h
    dsimp only at h
    omega
  · exact fun he ↦ ite_eq_left he

theorem gpFormB_minus_iff (a : Diagram P Q) :
    gpFormB a = weight (γ := .Bminus) a ↔ (base a).1 % 2 = 0 := by
  rw [minus]
  constructor
  · intro he
    have h := (gpFormB_even a).1
    rw [he] at h
    exact h
  · intro he
    exact ite_eq_right (show ¬ (base a).1 % 2 = 1 by omega)

abbrev Report (P Q : YoungDiagram) (z : Signs) := {a : Diagram P Q // gpFormB a = z}
abbrev Both (P Q : YoungDiagram) (z : Signs) := At .Bplus P Q z ⊕ At .Bminus P Q z

/-- Keep the actual painting and choose the unique label with even first coordinate. -/
def tagged (a : Report P Q z) : Both P Q z :=
  if h : (base a.val).1 % 2 = 1 then
    .inl ⟨a.val,((gpFormB_plus_iff _).mpr h).symm.trans a.property⟩
  else
    .inr ⟨a.val,((gpFormB_minus_iff _).mpr (by omega)).symm.trans a.property⟩

def erase (t : Both P Q z) : Diagram P Q := Sum.elim (fun a : At .Bplus P Q z ↦ a.val) (fun a : At .Bminus P Q z ↦ a.val) t

theorem erase_tagged (a : Report P Q z) : erase (tagged a) = a.val := by
  unfold tagged
  split <;> rfl

def reportEquiv (P Q : YoungDiagram) (he : z.1 % 2 = 0) : Report P Q z ≃ Both P Q z where
  toFun := tagged
  invFun t := ⟨erase t,by
    rcases t with ⟨a,rfl⟩|⟨a,rfl⟩
    · apply (gpFormB_plus_iff a).mpr
      rw [plus] at he
      dsimp only at he
      omega
    · apply (gpFormB_minus_iff a).mpr
      exact he⟩
  left_inv t := Subtype.ext (erase_tagged t)
  right_inv := by
    rintro (⟨a,rfl⟩|⟨a,rfl⟩)
    · rw [plus] at he
      dsimp only at he
      exact dite_eq_left (show (base a).1 % 2 = 1 by omega)
    · change (base a).1 % 2 = 0 at he
      exact dite_eq_right (show ¬ (base a).1 % 2 = 1 by omega)

theorem report_empty (P Q : YoungDiagram) (ho : z.1 % 2 ≠ 0) : IsEmpty (Report P Q z) :=
  ⟨fun a ↦ ho (a.property ▸ (gpFormB_even a.val).1)⟩

abbrev Row (xs : DualPart) (w : PPSet) (z : Signs) :=
  Report (L xs .Bplus w) (R xs .Bplus w) z

abbrev TableAt (xs : DualPart) (z : Signs) := Σ w : Selected xs .Bplus, Row xs w.val z

def tableEquiv (xs : DualPart) (he : z.1 % 2 = 0) : TableAt xs z ≃ Cells.All xs .B z :=
  (Equiv.sigmaCongrRight (fun w : Selected xs .Bplus ↦
    reportEquiv (L xs .Bplus w.val) (R xs .Bplus w.val) he)).trans
      (Equiv.sigmaSumDistrib _ _)

theorem card_both (xs : DualPart) (w : PPSet) (z : Signs) :
    Nat.card (Both (L xs .Bplus w) (R xs .Bplus w) z) = coeff (termsB xs w) z := by
  let e := Equiv.sumCongr (ordinaryAt .Bplus (L xs .Bplus w) (R xs .Bplus w) z)
    (ordinaryAt .Bminus (L xs .Bminus w) (R xs .Bminus w) z)
  refine (Nat.card_congr e.symm).trans ?_
  rw [Nat.card_sum,termsB_coeff]
  simp only [Nat.card_eq_fintype_card,Fintype.card_subtype,cardAtSignature]

theorem row_count (xs : DualPart) (w : PPSet) (z : Signs) :
    Nat.card (Row xs w z) = if z.1 % 2 = 0 then coeff (termsB xs w) z else 0 := by
  split
  · next he => exact (Nat.card_congr (reportEquiv _ _ he)).trans (card_both xs w z)
  · next ho =>
    let _ := report_empty (L xs .Bplus w) (R xs .Bplus w) ho
    simp

theorem table_count (h : OrbitInput xs .Bplus) (z : Signs) :
    Nat.card (TableAt xs z) = if z.1 % 2 = 0 then goodCount xs .B z else 0 := by
  split
  · next he =>
    exact (Nat.card_congr ((tableEquiv xs he).trans
      (allEquiv (s := .B) h z).symm)).trans (card_family (s := .B) h z)
  · next ho =>
    let _ : IsEmpty (TableAt xs z) := ⟨fun t ↦
      (report_empty (L xs .Bplus t.1.val) (R xs .Bplus t.1.val) ho).false t.2⟩
    simp

theorem untagged_count (h : OrbitInput xs .Bplus) (hw : w ∈ selections xs .Bplus) :
    Nat.card (Diagram (L xs .Bplus w) (R xs .Bplus w)) = countPBP xs .Bplus := by
  refine (Nat.card_congr (ordinary .Bplus (L xs .Bplus w) (R xs .Bplus w)).symm).trans ?_
  rw [Nat.card_eq_fintype_card]
  exact (length_atSelection xs .Bplus w).symm.trans (countPBP_exact h hw)

end BMSZ.Counting.LegacyTag
