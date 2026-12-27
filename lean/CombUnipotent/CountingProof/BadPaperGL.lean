import CombUnipotent.CountingProof.BadPaper

/-! # The graph in the proof of Counting Lemma 9.2

For an arbitrary pair satisfying the three bullets the bottom cells
still determine exactly one GL painting.  Imposing matching dots picks
one representative of each fibre of this surjection.
-/

namespace BMSZ.Counting.Bad
open Analysis (Kind)
open Orbit TypeA TypeA.Paper

variable {μ : YoungDiagram} {s : Kind}

/-- Delete the left d-strip, leaving the right column lengths intact. -/
def firstStrip (x : Printed μ s) : Keep (half μ true) (free s) :=
  let a := (printedEquiv μ s x).1.read
  ⟨a.u,a.downU,fun j ↦ (a.col j).2.2⟩

def jointStrip (x : Printed μ s) : Keep μ (free s) where
  v j := (firstStrip x).v j + (half μ false).colLen j
  anti _ _ h := Nat.add_le_add ((firstStrip x).anti h) ((half μ false).colLen_anti _ _ h)
  col j := by
    have := (firstStrip x).col j
    simp only [left_col,right_col] at this ⊢
    omega

theorem jointStrip_eq_iff (x y : Printed μ s) :
    jointStrip x = jointStrip y ↔ firstStrip x = firstStrip y := by
  constructor
  · intro he
    exact Keep.ext (funext fun j ↦ Nat.add_right_cancel (congrArg (fun k ↦ k.v j) he))
  · intro he
    apply Keep.ext
    simp only [jointStrip,he]

def repair (h : Uniform μ s) (x : Printed μ s) : Corrected μ s :=
  (correctedEquiv μ s).symm (restore h (jointStrip x))

theorem joint_repair (h : Uniform μ s) (x : Printed μ s) :
    jointStrip (repair h x).val = jointStrip x := by
  change keep (correctedEquiv μ s (repair h x)) = _
  rw [repair,Equiv.apply_symm_apply,keep_restore]

theorem repair_val (h : Uniform μ s) (x : Corrected μ s) : repair h x.val = x := by
  change (correctedEquiv μ s).symm (restore h (keep (correctedEquiv μ s x))) = _
  rw [restore_keep,Equiv.symm_apply_apply]

theorem repair_fixed (h : Uniform μ s) (x : Printed μ s) :
    (repair h x).val = x ↔ Matched x := by
  constructor
  · intro he
    rw [← he]
    exact (repair h x).property
  · intro hx
    exact congrArg Subtype.val (repair_val h ⟨x,hx⟩)

noncomputable def printedGL (h : Uniform μ s) (x : Printed μ s) : PAPGL (quaternionic s) μ :=
  correctedGL h (repair h x)

theorem printedGL_val (h : Uniform μ s) (x : Corrected μ s) :
    printedGL h x.val = correctedGL h x := by rw [printedGL,repair_val]

theorem printedGL_surjective (h : Uniform μ s) : Function.Surjective (printedGL h) := by
  intro g
  exact ⟨((correctedGL h).symm g).val,(printedGL_val h _).trans (Equiv.apply_symm_apply _ _)⟩

theorem printedGL_eq_iff (h : Uniform μ s) (x y : Printed μ s) :
    printedGL h x = printedGL h y ↔ firstStrip x = firstStrip y := by
  rw [printedGL,printedGL,(correctedGL h).injective.eq_iff,← jointStrip_eq_iff]
  constructor
  · intro he
    rw [← joint_repair h x,he,joint_repair]
  · intro he
    rw [repair,repair,he]

theorem printedGL_injective_iff (h : Uniform μ s) :
    Function.Injective (printedGL h) ↔ μ = ⊥ ∨ quaternionic s := by
  rw [← printed_eq_iff h]
  constructor
  · intro hi
    exact Nat.card_congr (Equiv.ofBijective _ ⟨hi,printedGL_surjective h⟩)
  · intro he x y hxy
    have hall := (common_iff_uniform h).mpr ((printed_eq_iff h).mp he)
    have hx := (matched_iff x).mpr (hall _)
    have hy := (matched_iff y).mpr (hall _)
    apply congrArg Subtype.val (a₁ := (⟨x,hx⟩ : Corrected μ s)) (a₂ := ⟨y,hy⟩)
    apply (correctedGL h).injective
    rwa [← printedGL_val,← printedGL_val]

/-- A genuine bottom cell, available only in a nonempty column. -/
def bottomBox (μ : YoungDiagram) (j : ℕ) (hj : 0 < μ.colLen j) : ↥μ.cells :=
  ⟨(μ.colLen j - 1,j),(YoungDiagram.mem_cells _).mpr
    (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))⟩

theorem left_pos (j : ℕ) (hj : 0 < μ.colLen j) : 0 < (half μ true).colLen j := by
  rw [left_col]
  omega

theorem extend_bottom (f : Boxes μ) (j : ℕ) (hj : 0 < μ.colLen j) :
    (extend f).paint (μ.colLen j - 1) j = f (bottomBox μ j hj) :=
  dite_eq_left (bottomBox μ j hj).property

/-- The exact condition of Lemma 9.2, quantified only over actual columns. -/
def BottomRelation (x : Printed μ s) (g : PAPGL (quaternionic s) μ) : Prop :=
  ∀ j (hj : 0 < μ.colLen j),
    x.1.val (bottomBox _ j (left_pos j hj)) = .d ↔ g.val (bottomBox _ j hj) = .d

private theorem real_bottom (h : Uniform μ s) (hf : free s = true)
    (x : Corrected μ s) (j : ℕ) :
    (printedEquiv μ s x.val).1.D.paint ((half μ true).colLen j - 1) j = .d ↔
      (extend (correctedGL h x).val).paint (μ.colLen j - 1) j = .d := by
  have he := bottom_iff h hf (correctedEquiv μ s x) j
  have hu : extend (correctedGL h x).val = (realEquiv h hf (correctedEquiv μ s x)).val := by
    have hval : ∀ a : AR μ, extend ((papReal μ).symm a).val = a.val :=
      fun a ↦ congrArg Subtype.val ((papReal μ).apply_symm_apply a)
    cases s <;> first | contradiction | exact hval _
  rw [hu]
  exact he

theorem printedGL_bottom (h : Uniform μ s) (hf : free s = true)
    (x : Printed μ s) : BottomRelation x (printedGL h x) := by
  intro j hj
  rw [← extend_bottom x.1.val j (left_pos j hj),← extend_bottom (printedGL h x).val j hj,
    printedGL,← real_bottom h hf]
  change (printedEquiv μ s x).1.D.paint _ _ = _ ↔ _
  rw [Ink.bottom,Ink.bottom]
  change (firstStrip x).v j < _ ↔ (firstStrip (repair h x).val).v j < _
  rw [(jointStrip_eq_iff _ _).mp (joint_repair h x)]

private theorem gl_bottom_ext (hf : free s = true) (g k : PAPGL (quaternionic s) μ)
    (he : ∀ j (hj : 0 < μ.colLen j),
      g.val (bottomBox μ j hj) = .d ↔ k.val (bottomBox μ j hj) = .d) : g = k := by
  suffices ht : ∀ g k : PAPGL false μ, (∀ j (hj : 0 < μ.colLen j),
      g.val (bottomBox μ j hj) = .d ↔ k.val (bottomBox μ j hj) = .d) → g = k by
    cases s <;> first | contradiction | exact ht g k he
  intro a b hab
  apply (papReal μ).injective
  apply AR.sign_inj
  funext j
  apply Bool.eq_iff_iff.mpr
  rw [AR.sign,AR.sign,decide_eq_true_eq,decide_eq_true_eq]
  change (extend a.val).paint _ _ = _ ↔ (extend b.val).paint _ _ = _
  by_cases hj : 0 < μ.colLen j
  · rw [extend_bottom _ j hj,extend_bottom _ j hj]
    exact hab j hj
  · have hn : (μ.colLen j - 1,j) ∉ μ.cells := by
      rw [YoungDiagram.mem_cells,YoungDiagram.mem_iff_lt_colLen]
      omega
    simp only [extend,dite_eq_right hn]

theorem bottomRelation_iff (h : Uniform μ s) (hf : free s = true)
    (x : Printed μ s) (g : PAPGL (quaternionic s) μ) :
    BottomRelation x g ↔ printedGL h x = g := by
  constructor
  · intro he
    exact gl_bottom_ext hf _ _ fun j hj ↦
      (printedGL_bottom h hf x j hj).symm.trans (he j hj)
  · rintro rfl
    exact printedGL_bottom h hf x

theorem bottom_unique_matched (h : Uniform μ s) (hf : free s = true)
    (g : PAPGL (quaternionic s) μ) : ∃! x : Printed μ s, Matched x ∧ BottomRelation x g := by
  let y := (correctedGL h).symm g
  refine ⟨y.val,⟨y.property,(bottomRelation_iff h hf _ _).mpr
    ((printedGL_val h y).trans (Equiv.apply_symm_apply _ _))⟩,?_⟩
  rintro x ⟨hx,hg⟩
  have he : (⟨x,hx⟩ : Corrected μ s) = y := by
    apply (correctedGL h).injective
    unfold y
    rw [← printedGL_val,Equiv.apply_symm_apply]
    exact (bottomRelation_iff h hf _ _).mp hg
  exact congrArg Subtype.val he

end BMSZ.Counting.Bad
