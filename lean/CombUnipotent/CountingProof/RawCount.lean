import CombUnipotent.CountingProof.BadGL

/-! # Exact scope of the missing dot condition in Counting Definition 8.5

Two simple independent choices on the left already detect the problem.
The strict comparison with the corrected count needs no parity assumption.
-/

namespace BMSZ.Counting.Bad
open Analysis (Kind)
open Orbit TypeA
variable {μ : YoungDiagram} {s : Kind} {c d : Bool} {xs : DualPart}

/-- Restriction to the finite set of cells determines the painting. -/
instance finiteInk (μ : YoungDiagram) (c d : Bool) : Finite (Ink μ c d) := by
  let f : Ink μ c d → (↥μ.cells → DRCSymbol) := fun a x ↦ a.D.paint x.val.1 x.val.2
  apply Finite.of_injective f
  intro a b he
  refine Ink.ext (PaintedYoungDiagram.eq_on (a.shape.trans b.shape.symm) ?_)
  intro i j hij
  rw [a.shape] at hij
  exact congrFun he ⟨(i,j),(YoungDiagram.mem_cells _).mpr hij⟩

theorem finiteRaw (μ : YoungDiagram) (s : Kind) : Finite (Raw μ s) := inferInstance

theorem empty_iff_cols : μ = ⊥ ↔ ∀ j, μ.colLen j = 0 := by
  constructor
  · rintro rfl j
    by_contra hp
    have hm : (0,j) ∈ (⊥ : YoungDiagram).cells :=
      (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_iff_lt_colLen.mpr
        (Nat.pos_of_ne_zero hp))
    simp at hm
  · intro h
    apply YoungDiagram.ext
    ext ⟨i,j⟩
    simp [YoungDiagram.mem_iff_lt_colLen,h]

/-- All dots. -/
def dots (μ : YoungDiagram) (c d : Bool) : Levels μ c d where
  z := μ.colLen
  u := μ.colLen
  downZ _ _ h := μ.colLen_anti _ _ h
  downU _ _ h := μ.colLen_anti _ _ h
  col _ := ⟨le_rfl,Nat.le_add_right _ _,le_rfl,Nat.le_add_right _ _⟩

/-- Put a d in the bottom cell of every nonempty column if d is allowed. -/
def bottoms (μ : YoungDiagram) (c d : Bool) : Levels μ c d where
  z j := μ.colLen j - d.toNat
  u j := μ.colLen j - d.toNat
  downZ _ _ h := Nat.sub_le_sub_right (μ.colLen_anti _ _ h) _
  downU _ _ h := Nat.sub_le_sub_right (μ.colLen_anti _ _ h) _
  col _ := by omega

def rawDots (μ : YoungDiagram) (s : Kind) : Raw μ s :=
  ((dots _ _ _).draw,(dots _ _ _).draw)

def rawBottoms (μ : YoungDiagram) (s : Kind) : Raw μ s :=
  ((bottoms _ _ _).draw,(dots _ _ _).draw)

theorem rawDots_common : Common (rawDots μ s) ↔ ∀ j, μ.colLen j % 2 = 0 := by
  rw [common_iff,funext_iff]
  apply forall_congr'
  intro j
  simp only [rawDots,Levels.read_draw,dots,left_col,right_col]
  omega

theorem rawBottoms_common (hf : free s = true) :
    Common (rawBottoms μ s) ↔ ∀ j, μ.colLen j = 0 ∨ μ.colLen j % 2 = 1 := by
  rw [common_iff,funext_iff]
  apply forall_congr'
  intro j
  simp only [rawBottoms,Levels.read_draw,bottoms,dots,left_col,right_col,hf,Bool.toNat_true]
  omega

theorem common_empty (he : μ = ⊥) (t : Raw μ s) : Common t := by
  rw [common_iff]
  funext j
  have ha := t.1.read.col j
  have hb := t.2.read.col j
  rw [left_col,empty_iff_cols.mp he] at ha
  rw [right_col,empty_iff_cols.mp he] at hb
  omega

theorem common_quaternionic (hq : quaternionic s) (he : ∀ j, μ.colLen j % 2 = 0)
    (t : Raw μ s) : Common t := by
  have hf : free s = false := by simp [free,hq]
  have ho : odd s = false := by cases s <;> first | rfl | contradiction
  rw [common_iff]
  funext j
  have ha := t.1.read.col j
  have hb := t.2.read.col j
  have hh := he j
  generalize t.1.read.z j = a, t.2.read.z j = b at ha hb ⊢
  simp only [left_col,right_col,ho,hf,rightC,Bool.false_and,Bool.toNat_false] at ha hb
  omega

/-- This sharper form also applies outside the parity hypotheses of (8.6) and (8.7). -/
theorem all_common_iff :
    (∀ t : Raw μ s, Common t) ↔ μ = ⊥ ∨ quaternionic s ∧ ∀ j, μ.colLen j % 2 = 0 := by
  constructor
  · intro h
    have he := rawDots_common.mp (h (rawDots μ s))
    by_cases hq : quaternionic s
    · exact .inr ⟨hq,he⟩
    have hf : free s = true := by simp [free,hq]
    have hd := (rawBottoms_common hf).mp (h (rawBottoms μ s))
    left
    exact empty_iff_cols.mpr fun j ↦ (hd j).resolve_right (by have := he j; omega)
  · rintro (he|⟨hq,he⟩)
    · exact common_empty he
    · exact common_quaternionic hq he

theorem common_iff_uniform (h : Uniform μ s) :
    (∀ t : Raw μ s, Common t) ↔ μ = ⊥ ∨ quaternionic s := by
  rw [all_common_iff]
  exact or_congr_right ⟨And.left,fun hq ↦ ⟨hq,uniform_even h (by simp [free,hq])⟩⟩

theorem paint_lt_raw_iff :
    Nat.card (Paint μ s) < Nat.card (Raw μ s) ↔ ¬∀ t : Raw μ s, Common t := by
  constructor
  · intro hlt hall
    let f : Paint μ s ≃ Raw μ s :=
      ⟨Subtype.val,fun t ↦ ⟨t,hall t⟩,fun _ ↦ rfl,fun _ ↦ rfl⟩
    exact hlt.ne (Nat.card_congr f)
  · intro h
    obtain ⟨t,ht⟩ := not_forall.mp h
    let _ := Fintype.ofFinite (Raw μ s)
    let _ := Fintype.ofFinite (Paint μ s)
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
    exact Fintype.card_subtype_lt ht

theorem raw_eq_paint_iff :
    Nat.card (Raw μ s) = Nat.card (Paint μ s) ↔ ∀ t : Raw μ s, Common t := by
  constructor
  · intro he
    by_contra hn
    exact (paint_lt_raw_iff.mpr hn).ne he.symm
  · intro hall
    exact Nat.card_congr (show Raw μ s ≃ Paint μ s from
      ⟨fun t ↦ ⟨t,hall t⟩,Subtype.val,fun _ ↦ rfl,fun _ ↦ rfl⟩)

theorem raw_strict (hne : μ ≠ ⊥) (hr : quaternionic s = false) :
    Nat.card (Paint μ s) < Nat.card (Raw μ s) := by
  rw [paint_lt_raw_iff,all_common_iff]
  simp [hne,hr]

theorem raw_eq_gl_iff (h : Uniform μ s) :
    Nat.card (Raw μ s) = Nat.card (PAP μ s) ↔ μ = ⊥ ∨ quaternionic s := by
  rw [← Nat.card_congr (glEquiv h),raw_eq_paint_iff,common_iff_uniform h]

theorem gl_lt_raw_iff (h : Uniform μ s) :
    Nat.card (PAP μ s) < Nat.card (Raw μ s) ↔ μ ≠ ⊥ ∧ quaternionic s = false := by
  rw [← Nat.card_congr (glEquiv h),paint_lt_raw_iff,common_iff_uniform h]
  simp

/-- Exact equality condition for the explicit product in Lemma 9.2. -/
theorem raw_eq_count_iff (hs : xs.SortedGE) (h : Valid xs s) :
    Nat.card (Raw (diagram xs hs) s) = glCount xs s ↔ diagram xs hs = ⊥ ∨ quaternionic s := by
  rw [← card_GL hs h,raw_eq_gl_iff (uniform hs h)]

theorem count_lt_raw_iff (hs : xs.SortedGE) (h : Valid xs s) :
    glCount xs s < Nat.card (Raw (diagram xs hs) s) ↔
      diagram xs hs ≠ ⊥ ∧ quaternionic s = false := by
  rw [← card_GL hs h,gl_lt_raw_iff (uniform hs h)]

end BMSZ.Counting.Bad
