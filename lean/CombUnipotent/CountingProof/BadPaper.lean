import CombUnipotent.CountingProof.APaper
import CombUnipotent.CountingProof.RawCountExact

/-! # Counting Definition 8.5 on the actual boxes

The printed alphabets and the additional equality of dot sets are
separate conditions.  Neither side tests the colour of a missing box.
-/

namespace BMSZ.Counting.Bad
open Analysis (Kind)
open Orbit TypeA TypeA.Paper

variable {μ : YoungDiagram} {s : Kind} {c d : Bool}

/-- The left alphabet in the second bullet. -/
def leftLetters (s : Kind) (a : DRCSymbol) : Prop :=
  match s with
  | .B | .M => a = .dot ∨ a = .c ∨ a = .d
  | .C | .D => a = .dot ∨ a = .d
  | .Cstar | .Dstar => a = .dot

/-- The right alphabet in the third bullet. -/
def rightLetters (s : Kind) (a : DRCSymbol) : Prop :=
  match s with
  | .C | .D => a = .dot ∨ a = .c
  | _ => a = .dot

abbrev Side (μ : YoungDiagram) (A : DRCSymbol → Prop) :=
  {f : Boxes μ // (extend f).PaperValid ∧ ∀ z, A (f z)}

theorem Ink.paper (x : Ink μ c d) : x.D.PaperValid := by
  refine ⟨x.D.paperCuts_iff.mpr x.mono,?_,?_,x.onlyC,x.onlyD⟩
  all_goals
    intro i j k h
    rcases x.letters i j with e|⟨e,_⟩|⟨e,_⟩ <;> simp [e] at h

def sideEquiv (μ : YoungDiagram) (A : DRCSymbol → Prop)
    (ha : ∀ a, A a ↔ a = .dot ∨ a = .c ∧ c ∨ a = .d ∧ d) :
    Side μ A ≃ Ink μ c d where
  toFun f := ⟨extend f.val,rfl,f.property.1.mono,by
    intro i j
    by_cases h : (i,j) ∈ μ.cells
    · simpa only [extend,dite_eq_left h] using (ha _).mp (f.property.2 ⟨(i,j),h⟩)
    · exact Or.inl (dite_eq_right h),f.property.1.col_c,f.property.1.col_d⟩
  invFun x := ⟨x.D.restrict μ x.shape,by rw [extend_restrict]; exact x.paper,
    fun z ↦ (ha _).mpr (x.letters z.val.1 z.val.2)⟩
  left_inv _ := Subtype.ext (restrict_extend _)
  right_inv x := Ink.ext (extend_restrict x.shape)

abbrev Printed (μ : YoungDiagram) (s : Kind) :=
  Side (half μ true) (leftLetters s) × Side (half μ false) (rightLetters s)

def printedEquiv (μ : YoungDiagram) (s : Kind) : Printed μ s ≃ Raw μ s :=
  Equiv.prodCongr
    (sideEquiv _ _ (fun a ↦ by
      cases s <;> simp [leftLetters,odd,root,free,quaternionic,DualPart.oddRows]))
    (sideEquiv _ _ (fun a ↦ by
      cases s <;> simp [rightLetters,rightC,odd,root,free,quaternionic,DualPart.oddRows]))

def AtDot (f : Boxes μ) (i j : ℕ) : Prop :=
  ∃ h : (i,j) ∈ μ.cells, f ⟨(i,j),h⟩ = .dot

def Matched (x : Printed μ s) : Prop :=
  ∀ i j, AtDot x.1.val i j ↔ AtDot x.2.val i j

abbrev Corrected (μ : YoungDiagram) (s : Kind) := {x : Printed μ s // Matched x}

theorem atDot_iff (f : Boxes μ) (i j : ℕ) :
    AtDot f i j ↔ (i,j) ∈ μ ∧ (extend f).paint i j = .dot := by
  rw [← YoungDiagram.mem_cells]
  by_cases h : (i,j) ∈ μ.cells <;> simp only [AtDot,extend,h] <;> simp

theorem matched_iff (x : Printed μ s) :
    Matched x ↔ Common (printedEquiv μ s x) := by
  simp only [Matched,atDot_iff]
  rfl

def correctedEquiv (μ : YoungDiagram) (s : Kind) : Corrected μ s ≃ Paint μ s :=
  (printedEquiv μ s).subtypeEquiv matched_iff

def glBoxes (μ : YoungDiagram) (s : Kind) : PAPGL (quaternionic s) μ ≃ PAP μ s := by
  cases s
  · exact papReal _
  · exact papReal _
  · exact papReal _
  · exact papReal _
  · exact papQuat _
  · exact papQuat _

noncomputable def correctedGL (h : Uniform μ s) : Corrected μ s ≃ PAPGL (quaternionic s) μ :=
  ((correctedEquiv μ s).trans (glEquiv h)).trans (glBoxes μ s).symm

theorem matched_all_iff :
    (∀ x : Printed μ s, Matched x) ↔
      μ = ⊥ ∨ quaternionic s ∧ ∀ j, μ.colLen j % 2 = 0 := by
  simp only [matched_iff]
  exact ((printedEquiv μ s).surjective.forall (p := Common)).symm.trans all_common_iff

theorem printed_eq_iff (h : Uniform μ s) :
    Nat.card (Printed μ s) = Nat.card (PAPGL (quaternionic s) μ) ↔
      μ = ⊥ ∨ quaternionic s := by
  rw [Nat.card_congr (printedEquiv μ s),Nat.card_congr (glBoxes μ s),raw_eq_gl_iff h]

theorem printed_overcount_iff (h : Uniform μ s) :
    Nat.card (PAPGL (quaternionic s) μ) < Nat.card (Printed μ s) ↔
      μ ≠ ⊥ ∧ quaternionic s = false := by
  rw [Nat.card_congr (printedEquiv μ s),Nat.card_congr (glBoxes μ s),gl_lt_raw_iff h]

theorem corrected_count {xs : DualPart} (hs : xs.SortedGE) (h : Valid xs s) :
    Nat.card (Corrected (diagram xs hs) s) =
      Nat.card (PAPGL (quaternionic s) (diagram xs hs)) ∧
    Nat.card (PAPGL (quaternionic s) (diagram xs hs)) = glCount xs s :=
  ⟨Nat.card_congr (correctedGL (uniform hs h)),(Nat.card_congr (glBoxes _ s)).trans
    (card_GL hs h)⟩

end BMSZ.Counting.Bad
