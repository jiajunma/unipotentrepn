import CombUnipotent.MYD.AlgorithmTail
import CombUnipotent.MYD.NaiveDescent

/-! # The image condition in (11.8)

We use the actual last two cells of a row of the painting. All tests below
use the corrected tail, including the extra cell in B. -/

namespace PBP

variable {τ υ ρ : PBP} {x y : DRCSymbol}

theorem HasTail.symbol (ht : τ.HasTail) : ∃ x, τ.paperTailSymbol = some x := by
  cases he : τ.paperTailSymbols.argmax DRCSymbol.layerOrd with
  | none => exact (ht.nonempty (List.argmax_eq_none.mp he)).elim
  | some x => exact ⟨x, he⟩

theorem HasTail.symbol_high (ht : τ.HasTail) (hx : τ.paperTailSymbol = some x)
    {z : DRCSymbol} (hm : z ∈ τ.paperTailSymbols) (hn : z ≠ .s) :
    x = .r ∨ x = .c ∨ x = .d := by
  have hs : x ≠ .s := fun h ↦ hn ((fst_zero τ).mp
    ((paperTailSignature_fst_zero_iff ht).mpr (h ▸ hx)) z hm)
  have hd : x ≠ .dot := fun h ↦ τ.paperTail_no_dot
    (List.argmax_mem (f := DRCSymbol.layerOrd) (show τ.paperTailSymbol = some .dot from h ▸ hx))
  cases x <;> simp_all

theorem HasTail.symbol_d (ht : τ.HasTail) (hx : τ.paperTailSymbol = some x)
    (hm : .d ∈ τ.paperTailSymbols) : x = .d :=
  Option.some.inj (hx.symm.trans ((epsilon_zero_iff_paperTailSymbol_d ht).mp
    ((d_mem_iff ht).mp hm)))

theorem HasTail.D_last (ht : τ.HasTail) (hx : τ.paperTailSymbol = some x)
    (hg : τ.γ = .D) {i : ℕ} (hi : τ.P.shape.colLen 0 = i + 1)
    (hn : τ.P.paint i 0 ≠ .s) :
    (x = .r ∨ x = .c ∨ x = .d) ∧ (τ.P.paint i 0 = .d → x = .d) := by
  have hl : τ.Q.shape.colLen 0 ≤ i := by
    rcases ht with ⟨hb,_⟩|⟨_,hl⟩
    · simp [hg] at hb
    · omega
  have hm : τ.P.paint i 0 ∈ τ.excessD := excessD_mem.mpr ⟨i,hl,by omega,rfl⟩
  constructor
  · by_cases hc : τ.correctD
    · exact ht.symbol_high hx (z := .c) (by simp [paperTailSymbols, hg, hc]) (by decide)
    · exact ht.symbol_high hx (by simpa only [paperTailSymbols, hg, ite_eq_right hc] using hm) hn
  · intro he
    apply ht.symbol_d hx
    rw [full_D_mem hg (by decide) (by decide), ← he]
    exact hm

theorem HasTail.Bplus (ht : τ.HasTail) (hx : τ.paperTailSymbol = some x)
    (hg : τ.γ = .Bplus) : x = .r ∨ x = .c ∨ x = .d := by
  apply ht.symbol_high hx (z := τ.tailExtraB) (by simp [paperTailSymbols, hg])
  unfold tailExtraB
  split_ifs; grind

theorem HasTail.B_last (ht : τ.HasTail) (hx : τ.paperTailSymbol = some x)
    (hg : IsB τ.γ) {i : ℕ} (hi : τ.Q.shape.colLen 0 = i + 1)
    (hn : τ.Q.paint i 0 ≠ .s) (hd : τ.Q.paint i 0 ≠ .dot) :
    (x = .r ∨ x = .c ∨ x = .d) ∧ (τ.Q.paint i 0 = .d → x = .d) := by
  have hl : τ.P.shape.colLen 0 ≤ i + 1 := by
    rcases ht with ⟨_,hl⟩|⟨h,_⟩
    · omega
    · simp [IsB, h] at hg
  have hm : τ.Q.paint i 0 ∈ τ.paperTailSymbols := by
    rw [full_B hg, List.mem_cons, excessB_mem]
    by_cases he : τ.P.shape.colLen 0 ≤ i
    · exact .inr ⟨i, he, by omega, rfl⟩
    · left
      simp [tailExtraB, show τ.P.shape.colLen 0 = i + 1 by omega, hn, hd]
  exact ⟨ht.symbol_high hx hm hn, fun he ↦ ht.symbol_d hx (he ▸ hm)⟩

/-- The alternatives on the right of (11.8). -/
def BalancedImage (τ : PBP) (y : DRCSymbol) : Prop :=
  y = .d ∨ ((y = .r ∨ y = .c) ∧ (.s ∈ τ.paperTailSymbols ∨ .c ∈ τ.paperTailSymbols))

theorem BalancedImage.of_high (hh : y = .r ∨ y = .c ∨ y = .d)
    (h : y ≠ .d → .s ∈ τ.paperTailSymbols ∨ .c ∈ τ.paperTailSymbols) :
    τ.BalancedImage y := by unfold BalancedImage; grind

/-- When the two middle rows tie, the cell next to the start of the
D tail is at the bottom of the next first column. -/
theorem balanced_image_D (hg : τ.γ = .D) (h : τ.IsDescent υ) (k : υ.IsDescent ρ)
    (hb : τ.P.shape.colLen 1 = τ.Q.shape.colLen 0 + 1)
    (ht : ρ.HasTail) (hy : ρ.paperTailSymbol = some y) : τ.BalancedImage y := by
  obtain ⟨_,hd,_,_,hp,_⟩ := twoShapes hg h k
  let i := τ.Q.shape.colLen 0
  have hl : ρ.P.shape.colLen 0 = i + 1 := by
    rw [hp, YoungDiagram.colLen_shiftLeft]; exact hb
  have hρ : (i, 0) ∈ ρ.P.shape := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
  have hz : (i, 1) ∈ τ.P.shape := YoungDiagram.mem_shiftLeft.mp (hp ▸ hρ)
  have ha : (i, 0) ∈ τ.P.shape :=
    τ.P.shape.isLowerSet (Prod.mk_le_mk.mpr ⟨le_rfl, Nat.zero_le _⟩) hz
  have hnd : τ.P.paint i 0 ≠ .dot := fun e ↦ (lt_irrefl i)
    (YoungDiagram.mem_iff_lt_colLen.mp ((τ.dot_match i 0).mp ⟨ha,e⟩).1)
  have hm := τ.mono_P i 0 i 1 le_rfl (by decide) hz
  have hs : τ.P.paint i 1 ≠ .s := by
    intro e
    have he : τ.P.paint i 0 = .s := by
      rw [e] at hm
      revert hm hnd
      cases τ.P.paint i 0 <;> decide
    exact Nat.zero_ne_one (τ.row_s i .L .L 0 1 he e).2
  have he : ρ.P.paint i 0 = if τ.correctD then .r else τ.P.paint i 1 := by
    simpa only [i, and_true] using twoStep_paint_D hg h k hρ
  obtain ⟨hh, hd'⟩ := ht.D_last hy hd hl (by rw [he]; split <;> simp [hs])
  refine BalancedImage.of_high hh fun hny ↦ ?_
  by_cases hc : τ.correctD
  · exact .inr (by simp [paperTailSymbols, hg, hc])
  have hnd' : τ.P.paint i 1 ≠ .d := fun e ↦ hny (hd' (by rw [he, ite_eq_right hc, e]))
  have hm' : τ.P.paint i 0 ∈ τ.excessD :=
    excessD_mem.mpr ⟨i,le_rfl,YoungDiagram.mem_iff_lt_colLen.mp ha,rfl⟩
  rw [paperTailSymbols, hg]
  simp only [ite_eq_right hc]
  by_cases es : τ.P.paint i 0 = .s
  · exact .inl (es ▸ hm')
  by_cases ec : τ.P.paint i 0 = .c
  · exact .inr (ec ▸ hm')
  have hr : τ.P.paint i 0 = .r := by
    revert hm hnd hnd' es ec
    cases τ.P.paint i 0 <;> cases τ.P.paint i 1 <;> decide
  have ez : τ.P.paint i 1 = .c := by
    have hn : τ.P.paint i 1 ≠ .r := fun e ↦ Nat.zero_ne_one (τ.row_r i .L .L 0 1 hr e).2
    rw [hr] at hm
    revert hm hnd' hn
    cases τ.P.paint i 1 <;> decide
  let j := τ.P.shape.colLen 0 - 1
  have hij : i ≤ j := Nat.le_sub_one_of_lt (YoungDiagram.mem_iff_lt_colLen.mp ha)
  have hj : j < τ.P.shape.colLen 0 := by have := YoungDiagram.mem_iff_lt_colLen.mp ha; unfold j; omega
  have hnj : ¬(τ.P.paint j 0 = .r ∨ τ.P.paint j 0 = .d) := by
    intro hj'
    apply hc
    unfold correctD
    simp only [hb, Nat.add_sub_cancel]
    exact ⟨trivial, hr, ez, hj'⟩
  have hmj := τ.mono_P i 0 j 0 hij le_rfl (YoungDiagram.mem_iff_lt_colLen.mpr hj)
  rw [hr] at hmj
  refine .inr (excessD_mem.mpr ⟨j,hij,hj,?_⟩)
  revert hmj hnj
  cases τ.P.paint j 0 <;> decide


/-- A dot at the B boundary makes the middle descent land in B⁺. -/
theorem B_label_of_dot (hg : IsB τ.γ) (h : τ.IsDescent υ) (k : υ.IsDescent ρ)
    (hl : τ.P.shape.colLen 0 ≤ τ.Q.shape.colLen 0)
    (he : τ.Q.paint (τ.P.shape.colLen 0 - 1) 0 = .dot) : ρ.γ = .Bplus := by
  have hh := congrArg Prod.fst (tag_boundary hg h k hl)
  rcases (twoShapesB hg h k).2.1 with hb|hb
  · exact hb
  · rcases hg with ha|ha <;>
      simp [boundary, he, tailExtraB, tag, hb, ha, DRCSymbol.tailContrib] at hh

/-- In type B the boundary cell is read on the right. A low second
cell forces the first cell to be a dot, hence the new tag is B⁺. -/
theorem balanced_image_B (hg : IsB τ.γ) (h : τ.IsDescent υ) (k : υ.IsDescent ρ)
    (hb : τ.Q.shape.colLen 1 = τ.P.shape.colLen 0) (hpos : 0 < τ.P.shape.colLen 0)
    (ht : ρ.HasTail) (hy : ρ.paperTailSymbol = some y) : τ.BalancedImage y := by
  obtain ⟨_,hd,_,_,_,hq⟩ := twoShapesB hg h k
  let i := τ.P.shape.colLen 0 - 1
  have hi : τ.P.shape.colLen 0 = i + 1 := (Nat.sub_add_cancel hpos).symm
  have hl : ρ.Q.shape.colLen 0 = i + 1 := by rw [hq, YoungDiagram.colLen_shiftLeft, hb, hi]
  have hρ : (i, 0) ∈ ρ.Q.shape := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
  have hz : (i, 1) ∈ τ.Q.shape := YoungDiagram.mem_shiftLeft.mp (hq ▸ hρ)
  have hm := τ.mono_Q i 0 i 1 le_rfl (by decide) hz
  have hn : τ.Q.paint i 1 ≠ .c := by
    have ha := τ.sym_Q i 1 hz
    rcases hg with e|e <;> simp [e, DRCSymbol.allowed] at ha <;> grind
  have hl' : τ.P.shape.colLen 0 ≤ τ.Q.shape.colLen 0 :=
    hb ▸ τ.Q.shape.colLen_anti 0 1 (by decide)
  have he : ρ.Q.paint i 0 = τ.Q.paint i 1 := (twoStep_paint_B hg h k).2 _ _ hρ
  have hlow (e : τ.Q.paint i 0 = .dot ∨ τ.Q.paint i 0 = .s) :
      .s ∈ τ.paperTailSymbols ∨ .c ∈ τ.paperTailSymbols := by
    rw [full_B hg, List.mem_cons, List.mem_cons]
    unfold tailExtraB
    change τ.Q.paint (τ.P.shape.colLen 0 - 1) 0 = .dot ∨
      τ.Q.paint (τ.P.shape.colLen 0 - 1) 0 = .s at e
    split_ifs <;> grind
  by_cases hdot : τ.Q.paint i 0 = .dot
  · exact BalancedImage.of_high (ht.Bplus hy (B_label_of_dot hg h k hl' hdot))
      fun _ ↦ hlow (.inl hdot)
  have hs : τ.Q.paint i 1 ≠ .s := by
    intro e
    have ha : τ.Q.paint i 0 = .s := by
      rw [e] at hm
      revert hm hdot
      cases τ.Q.paint i 0 <;> decide
    exact Nat.zero_ne_one (τ.row_s i .R .R 0 1 ha e).2
  have hx : τ.Q.paint i 1 ≠ .dot := by
    revert hm hdot
    cases τ.Q.paint i 0 <;> cases τ.Q.paint i 1 <;> decide
  obtain ⟨hh,hd'⟩ := ht.B_last hy hd hl (he.symm ▸ hs) (he.symm ▸ hx)
  refine BalancedImage.of_high hh fun hny ↦ hlow (.inr ?_)
  have hnd : τ.Q.paint i 1 ≠ .d := fun e ↦ hny (hd' (he.trans e))
  have hr : τ.Q.paint i 1 = .r := by
    revert hs hx hn hnd
    cases τ.Q.paint i 1 <;> decide
  have hnr : τ.Q.paint i 0 ≠ .r := fun e ↦ Nat.zero_ne_one (τ.row_r i .R .R 0 1 e hr).2
  rw [hr] at hm
  revert hm hdot hnr
  cases τ.Q.paint i 0 <;> decide


/-- The last unmatched P cell in C is neither a dot nor s.
The C to D rule preserves it. -/
theorem balanced_symbol_C (hg : υ.γ = .C) (k : υ.IsDescent ρ)
    (he : υ.P.shape.colLen 0 = υ.Q.shape.colLen 0 + 1)
    (ht : ρ.HasTail) (hy : ρ.paperTailSymbol = some y) : y ≠ .s := by
  let i := υ.Q.shape.colLen 0
  have hg' : ρ.γ = .D := by simp [k.label, nextType, hg, descentType]
  have hl : ρ.P.shape.colLen 0 = i + 1 := by
    simp only [k.shapeP,nextShapeP,hg,descentSide]
    exact he
  have hm : (i,0) ∈ υ.P.shape := YoungDiagram.mem_iff_lt_colLen.mpr (by unfold i; omega)
  have hn : υ.P.paint i 0 ≠ .dot := fun e ↦ (lt_irrefl i)
    (YoungDiagram.mem_iff_lt_colLen.mp ((υ.dot_match i 0).mp ⟨hm,e⟩).1)
  have hq : ¬i < υ.Q.shape.colLen 1 := (υ.Q.shape.colLen_anti 0 1 (by decide)).not_gt
  have ha := υ.sym_P i 0 hm
  simp [hg,DRCSymbol.allowed,hn] at ha
  have hs : ρ.P.paint i 0 ≠ .s := by
    rw [k.paintP i 0 (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))]
    simp only [nextPaintP,hg,descentPaintL_CD,ite_eq_right hq,low_iff υ.mono_P hm]
    rcases ha with e|e|e <;> rw [e] <;> decide
  have := (ht.D_last hy hg' hl hs).1
  grind

/-- If the last M cell on the right is a dot, all cells on the left
in the same column are dots. Otherwise its r or d survives. -/
theorem balanced_symbol_M (hg : υ.γ = .M) (k : υ.IsDescent ρ)
    (he : υ.Q.shape.colLen 0 = υ.P.shape.colLen 0) (hp : 0 < υ.P.shape.colLen 0)
    (ht : ρ.HasTail) (hy : ρ.paperTailSymbol = some y) : y ≠ .s := by
  let i := υ.P.shape.colLen 0 - 1
  have hi : υ.P.shape.colLen 0 = i + 1 := (Nat.sub_add_cancel hp).symm
  have hl : ρ.Q.shape.colLen 0 = i + 1 := by
    simp [k.shapeQ,nextShapeQ,hg,descentSide,he,hi]
  have hm : (i,0) ∈ υ.Q.shape := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
  by_cases hd : υ.Q.paint i 0 = .dot
  · have ⟨hm',hd'⟩ := (υ.dot_match i 0).mpr ⟨hm,hd⟩
    have hb : ρ.γ = .Bplus := by
      rw [k.label, nextType, dite_eq_left hg, descentType_M, ite_eq_right]
      rintro ⟨⟨j,l⟩,hj⟩
      obtain ⟨hj, (rfl : l = 0), hc⟩ := Finset.mem_filter.mp hj
      have hj' := YoungDiagram.mem_iff_lt_colLen.mp ((YoungDiagram.mem_cells _).mp hj)
      have hn := υ.mono_P j 0 i 0 (by omega) le_rfl hm'
      change υ.P.paint j 0 = .c at hc
      rw [hd',hc] at hn
      exact (by decide : ¬DRCSymbol.c.layerOrd ≤ DRCSymbol.dot.layerOrd) hn
    have := ht.Bplus hy hb
    grind
  have hs := υ.sourceL (show descentSide υ.γ = .L by rw [hg]; rfl)
  have hl' : ¬ i < dotScolLen υ.P (0+1) := fun h ↦ hd (hs.left_dot h).2
  have hr' : ¬ i < dotScolLen υ.Q 0 := fun h ↦ hd (hs.low_other.mp h).2
  have hm' : ρ.Q.paint i 0 = υ.Q.paint i 0 := by
    rw [k.paintQ i 0 (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))]
    simp only [nextPaintQ,hg,descentPaintR_MB,ite_eq_right hl',ite_eq_right hr']
  have hb : IsB ρ.γ := by
    rw [k.label, nextType, dite_eq_left hg, descentType_M]
    split <;> simp [IsB]
  have hns : ρ.Q.paint i 0 ≠ .s := hm'.symm ▸ hs.none i 0
  have := (ht.B_last hy hb hl hns (hm'.symm ▸ hd)).1
  grind

end PBP
