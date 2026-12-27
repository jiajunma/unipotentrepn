import CombUnipotent.CountingProof.QuaternionicPaperInput
import CombUnipotent.CountingProof.FixedCount

/-!
# The two quaternionic filling procedures in combunipotent/drc.py

The input consists of two Young diagrams in column convention. A choice
is the deletion vector of fill_r. Its entries are zero beyond the final
column. The final test is precisely fill_rdot with its indicated swap.
-/

noncomputable section
namespace BMSZ.Counting.LegacyStarFill
open Pieri LayerCuts LayerCuts.Cuts Orbit
variable {P Q : YoungDiagram} {i j : ℕ}

/-- A possible output vector of yield_r_del applied to frow_data. -/
def Deletions (Q : YoungDiagram) :=
  {d : ℕ → ℕ // ∀ j, d j ≤ Q.colLen j - Q.colLen (j+1)}

namespace Deletions

def height (d : Deletions Q) (j : ℕ) : ℕ := Q.colLen j - d.val j

theorem bounds (d : Deletions Q) (j : ℕ) :
    Q.colLen (j+1) ≤ d.height j ∧ d.height j ≤ Q.colLen j := by
  have := Q.colLen_anti j (j+1) (Nat.le_succ j)
  have := d.property j
  unfold height
  omega

theorem restore (d : Deletions Q) (j : ℕ) : d.height j + d.val j = Q.colLen j :=
  Nat.sub_add_cancel ((d.property j).trans (Nat.sub_le _ _))

theorem anti (d : Deletions Q) : Antitone d.height :=
  antitone_nat_of_succ_le fun j ↦ (d.bounds (j+1)).2.trans (d.bounds j).1

def retained (d : Deletions Q) : YoungDiagram := Bad.cut Q d.height d.anti

theorem col (d : Deletions Q) (j : ℕ) : d.retained.colLen j = d.height j :=
  Bad.cut_col d.anti (d.bounds j).2

theorem strip (d : Deletions Q) : Vertical d.retained Q :=
  vertical_iff.mpr fun j ↦ by rw [d.col]; exact d.bounds j

def recover (T : YoungDiagram) (h : Vertical T Q) : Deletions Q :=
  ⟨fun j ↦ Q.colLen j - T.colLen j,fun j ↦ Nat.sub_le_sub_left (vertical_iff.mp h j).1 _⟩

theorem recover_height {T : YoungDiagram} (h : Vertical T Q) (j : ℕ) :
    (recover T h).height j = T.colLen j := by
  have := (vertical_iff.mp h j).2
  simp only [recover,height]
  omega

theorem recover_retained (d : Deletions Q) : recover d.retained d.strip = d := by
  apply Subtype.ext
  funext j
  change Q.colLen j - d.retained.colLen j = d.val j
  rw [d.col]
  have := d.restore j
  omega

theorem retained_recover {T : YoungDiagram} (h : Vertical T Q) :
    (recover T h).retained = T :=
  Chain.col_inj (funext fun j ↦ ((recover T h).col j).trans (recover_height h j))

end Deletions

/-- The integer inequalities in fill_rdot, with zero padding. -/
def RDot (a b : ℕ → ℕ) : Prop :=
  ∀ j, a j ≥ b j ∧ (a j : ℤ) - b j ≤ (a j : ℤ) - a (j+1)

theorem rdot_iff {a b : ℕ → ℕ} :
    RDot a b ↔ ∀ j, a (j+1) ≤ b j ∧ b j ≤ a j := by
  unfold RDot
  exact forall_congr' fun j ↦ by omega

/-- The outer swap leaves the pair (retained right, left). -/
def CS (P Q : YoungDiagram) := {d : Deletions Q // RDot d.height P.colLen}

/-- The second swap makes the interlacing test read (left, retained right). -/
def DS (P Q : YoungDiagram) := {d : Deletions Q // RDot P.colLen d.height}

theorem cs_iff (d : Deletions Q) : RDot d.height P.colLen ↔ Vertical P d.retained := by
  rw [rdot_iff,vertical_iff]
  simp only [d.col]

theorem ds_iff (d : Deletions Q) : RDot P.colLen d.height ↔ Vertical d.retained P := by
  rw [rdot_iff,vertical_iff]
  simp only [d.col]

def middleCS (P Q : YoungDiagram) : CS P Q ≃ MiddleC P Q where
  toFun d := ⟨d.val.retained,(cs_iff d.val).mp d.property,d.val.strip⟩
  invFun u := ⟨Deletions.recover u.val u.property.2,
    (cs_iff _).mpr (by rw [Deletions.retained_recover]; exact u.property.1)⟩
  left_inv d := Subtype.ext d.val.recover_retained
  right_inv u := Subtype.ext (Deletions.retained_recover u.property.2)

def middleDS (P Q : YoungDiagram) : DS P Q ≃ MiddleD P Q where
  toFun d := ⟨d.val.retained,(ds_iff d.val).mp d.property,d.val.strip⟩
  invFun u := ⟨Deletions.recover u.val u.property.2,
    (ds_iff _).mpr (by rw [Deletions.retained_recover]; exact u.property.1)⟩
  left_inv d := Subtype.ext d.val.recover_retained
  right_inv u := Subtype.ext (Deletions.retained_recover u.property.2)

def fillCS (P Q : YoungDiagram) : CS P Q ≃ PaperC P Q :=
  (middleCS P Q).trans ((middleEquivC P Q).symm.trans
    (Paper.paths _ _ (f := onlySR false false) (g := onlySR true true) trivial trivial).symm)

def fillDS (P Q : YoungDiagram) : DS P Q ≃ PaperD P Q :=
  (middleDS P Q).trans ((middleEquivD P Q).symm.trans
    (Paper.paths _ _ (f := onlySR true false) (g := onlySR false true) trivial trivial).symm)

theorem cs_left (d : CS P Q) (hi : i < P.colLen j) :
    (fillCS P Q d).left.paint i j = .dot :=
  paperC_left _ (YoungDiagram.mem_iff_lt_colLen.mpr hi)

theorem cs_right (d : CS P Q) (hi : i < Q.colLen j) :
    (fillCS P Q d).right.paint i j =
      if i < P.colLen j then .dot else if i < d.val.height j then .s else .r := by
  change (((pathC (middleCS P Q d)).right.read).draw Q).paint i j = _
  rw [draw_mem hi]
  simp only [symbol,Chain.read,pathC,
    show (middleCS P Q d).val = d.val.retained from rfl,d.val.col,hi,↓reduceIte]

theorem ds_left (d : DS P Q) (hi : i < P.colLen j) :
    (fillDS P Q d).left.paint i j = if i < d.val.height j then .dot else .s := by
  change (((pathD (middleDS P Q d)).left.read).draw P).paint i j = _
  rw [draw_mem hi]
  simp only [symbol,Chain.read,pathD,
    show (middleDS P Q d).val = d.val.retained from rfl,d.val.col,hi,↓reduceIte]

theorem ds_right (d : DS P Q) (hi : i < Q.colLen j) :
    (fillDS P Q d).right.paint i j = if i < d.val.height j then .dot else .r := by
  change (((pathD (middleDS P Q d)).right.read).draw Q).paint i j = _
  rw [draw_mem hi]
  simp only [symbol,Chain.read,pathD,
    show (middleDS P Q d).val = d.val.retained from rfl,d.val.col,hi,↓reduceIte]
  split_ifs <;> rfl

/-- The source's countdrcform returns dot, r, s, c, d in that order. -/
def gp_form_CS (a : PaperC P Q) : Signs :=
  (a.count .dot + a.count .c + a.count .d + a.count .r * 2,
   a.count .dot + a.count .c + a.count .d + a.count .s * 2)

def gp_form_DS (a : PaperD P Q) : Signs :=
  let n := a.left.shape.card + a.right.shape.card
  (n,n)

theorem form_CS (a : PaperC P Q) : gp_form_CS a = cellSignC a :=
  Prod.ext (by simp only [gp_form_CS,cellSignC]; omega)
    (by simp only [gp_form_CS,cellSignC]; omega)

theorem form_DS (a : PaperD P Q) : gp_form_DS a = cellSignD a := rfl

theorem cs_area (d : CS P Q) :
    gp_form_CS (fillCS P Q d) =
      (2*P.card + 2*(Q.card - d.val.retained.card),
       2*P.card + 2*(d.val.retained.card - P.card)) := by
  rw [form_CS,cellSignC_path,middle_sign]
  have h : middleC (fillCS P Q d).toPath = middleCS P Q d := by
    let e := Paper.paths P Q (f := onlySR false false) (g := onlySR true true) trivial trivial
    change (middleEquivC P Q) (e (e.symm ((middleEquivC P Q).symm (middleCS P Q d)))) = _
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  rw [h]
  rfl

theorem ds_area (d : DS P Q) :
    gp_form_DS (fillDS P Q d) = (P.card+Q.card,P.card+Q.card) :=
  cellSignD_path _

def csAt (P Q : YoungDiagram) (z : Signs) :
    {d : CS P Q // gp_form_CS (fillCS P Q d) = z} ≃ {a : PaperC P Q // cellSignC a = z} :=
  (fillCS P Q).subtypeEquiv fun d ↦ by rw [form_CS]

def dsAt (P Q : YoungDiagram) (z : Signs) :
    {d : DS P Q // gp_form_DS (fillDS P Q d) = z} ≃ {a : PaperD P Q // cellSignD a = z} :=
  (fillDS P Q).subtypeEquiv fun d ↦ by rw [form_DS]

open DualPart Quaternionic
variable {xs : DualPart} {w : PPSet}

/-- For an admissible shape selection, survival of the two filling steps
already forces the selection to be empty. -/
theorem cs_empty_selection (h : OrbitInput xs .C) (hw : w ∈ selections xs .C)
    (d : CS (L xs .C w) (R xs .C w)) : w = ∅ :=
  paper_selection_C h hw (fillCS _ _ d)

theorem ds_empty_selection (h : OrbitInput xs .D) (hw : w ∈ selections xs .D)
    (d : DS (L xs .D w) (R xs .D w)) : w = ∅ :=
  paper_selection_D h hw (fillDS _ _ d)

abbrev AllCS (xs : DualPart) := Σ w : Selection xs .C, CS (L xs .C w.val) (R xs .C w.val)
abbrev AllDS (xs : DualPart) := Σ w : Selection xs .D, DS (L xs .D w.val) (R xs .D w.val)

def allCS (xs : DualPart) : AllCS xs ≃ AllPaperC xs :=
  Equiv.sigmaCongrRight fun w : Selection xs .C ↦ fillCS (L xs .C w.val) (R xs .C w.val)
def allDS (xs : DualPart) : AllDS xs ≃ AllPaperD xs :=
  Equiv.sigmaCongrRight fun w : Selection xs .D ↦ fillDS (L xs .D w.val) (R xs .D w.val)

def allCSAt (xs : DualPart) (z : Signs) :
    {d : AllCS xs // gp_form_CS (fillCS _ _ d.2) = z} ≃
      {a : AllPaperC xs // cellSignC a.2 = z} :=
  (allCS xs).subtypeEquiv fun d ↦ by rw [form_CS]; rfl

def allDSAt (xs : DualPart) (z : Signs) :
    {d : AllDS xs // gp_form_DS (fillDS _ _ d.2) = z} ≃
      {a : AllPaperD xs // cellSignD a.2 = z} :=
  (allDS xs).subtypeEquiv fun d ↦ by rw [form_DS]; rfl

theorem cs_count (h : OrbitInput xs .C) (z : Signs) :
    Nat.card {d : AllCS xs // gp_form_CS (fillCS _ _ d.2) = z} = countC xs z := by
  rw [Nat.card_congr (allCSAt xs z),Nat.card_congr (selectedCAt h z),countC_eq h]

theorem ds_count (h : OrbitInput xs .D) (z : Signs) :
    Nat.card {d : AllDS xs // gp_form_DS (fillDS _ _ d.2) = z} = countD xs z := by
  rw [Nat.card_congr (allDSAt xs z),Nat.card_congr (selectedDAt h z),countD_eq h]

end BMSZ.Counting.LegacyStarFill
