import CombUnipotent.MYD.Compute

/-!
# The two diagrams of a naive descent

Let U be the side that can carry s, V the other side. Shift U and
turn its s entries into dots. Fill the remaining dots of V by s.
All statements use the original global row condition. No dimensional
or special-shape hypothesis is needed.
-/

namespace PBP.Redistribute

variable {U V : PaintedYoungDiagram} {i j k : ℕ} {x : DRCSymbol}

theorem low (h : U.layerMonotone) :
    i < dotScolLen U j ↔ (i,j) ∈ U.shape ∧ (U.paint i j).layerOrd ≤ 1 := by
  rw [dotScolLen_eq_dotSdiag_colLen _ h, ← YoungDiagram.mem_iff_lt_colLen,
    mem_dotSdiag_iff]

theorem low_mono (h : U.layerMonotone) {a b : ℕ} (hi : i ≤ a) (hj : j ≤ b)
    (hl : a < dotScolLen U b) : i < dotScolLen U j := by
  obtain ⟨hm,hp⟩ := (low h).mp hl
  exact (low h).mpr ⟨U.shape.isLowerSet (Prod.mk_le_mk.mpr ⟨hi,hj⟩) hm,
    (h _ _ _ _ hi hj hm).trans hp⟩

/-- Shift away column zero. -/
def crop (U : PaintedYoungDiagram) : PaintedYoungDiagram where
  shape := U.shape.shiftLeft
  paint i j := if i < dotScolLen U (j+1) then .dot else U.paint i (j+1)
  paint_outside := by
    intro i j hm
    rw [YoungDiagram.mem_shiftLeft] at hm
    split
    · rfl
    · exact U.paint_outside _ _ hm

/-- Replace precisely the surplus dots by s. -/
def refill (U V : PaintedYoungDiagram) (hv : V.layerMonotone) : PaintedYoungDiagram where
  shape := V.shape
  paint i j := if i < dotScolLen U (j+1) then .dot
    else if i < dotScolLen V j then .s else V.paint i j
  paint_outside := by
    intro i j hm
    split_ifs with _ hl
    · rfl
    · exact (hm ((low hv).mp hl).1).elim
    · exact V.paint_outside _ _ hm

theorem crop_high (hx : 1 < x.layerOrd) :
    (crop U).paint i j = x → U.paint i (j+1) = x := by
  simp only [crop]
  split
  · rintro rfl; contradiction
  · exact id

theorem refill_high (hv : V.layerMonotone) (hx : 1 < x.layerOrd) :
    (refill U V hv).paint i j = x → V.paint i j = x := by
  simp only [refill]
  split_ifs
  · rintro rfl; contradiction
  · rintro rfl; contradiction
  · exact id

theorem crop_not_s (hu : U.layerMonotone) : (crop U).paint i j ≠ .s := by
  simp only [crop]
  split
  · simp
  · rename_i hn
    intro he
    exact hn ((low hu).mpr ⟨U.cell_of_ne_dot (by decide) he,by rw [he]; decide⟩)

theorem crop_mono (hu : U.layerMonotone) : (crop U).layerMonotone := by
  intro i j a b hi hj hm
  have hm' := YoungDiagram.mem_shiftLeft.mp hm
  have ht := hu i (j+1) a (b+1) hi (Nat.succ_le_succ hj) hm'
  simp only [crop]
  split_ifs with hl hr hr
  · exact le_rfl
  · exact Nat.zero_le _
  · exact (hl (low_mono hu hi (Nat.succ_le_succ hj) hr)).elim
  · exact ht

theorem refill_mono (hu : U.layerMonotone) (hv : V.layerMonotone) :
    (refill U V hv).layerMonotone := by
  intro i j a b hi hj hm
  have ht := hv i j a b hi hj hm
  have hd : a < dotScolLen U (b+1) → i < dotScolLen U (j+1) :=
    low_mono hu hi (Nat.succ_le_succ hj)
  have hs : a < dotScolLen V b → i < dotScolLen V j := low_mono hv hi hj
  have hq : (V.paint a b).layerOrd ≤ 1 → a < dotScolLen V b :=
    fun h ↦ (low hv).mpr ⟨hm,h⟩
  simp only [refill]
  split_ifs <;> try exact Nat.zero_le _
  all_goals try exact ht
  all_goals simp only [show DRCSymbol.s.layerOrd = 1 from rfl,
    show DRCSymbol.dot.layerOrd = 0 from rfl]
  all_goals omega

abbrev NoRepeat (U : PaintedYoungDiagram) (x : DRCSymbol) : Prop :=
  ∀ i j k, U.paint i j = x → U.paint i k = x → j = k

abbrev SameDots (U V : PaintedYoungDiagram) : Prop :=
  ∀ i j, ((i,j) ∈ U.shape ∧ U.paint i j = .dot) ↔
    ((i,j) ∈ V.shape ∧ V.paint i j = .dot)

structure Source (U V : PaintedYoungDiagram) : Prop where
  mono : U.layerMonotone
  other : V.layerMonotone
  dots : SameDots U V
  one : NoRepeat U .s
  none : ∀ i j, V.paint i j ≠ .s

variable (h : Source U V)

include h in
theorem Source.left_dot (ha : i < dotScolLen U (j+1)) :
    (i,j) ∈ V.shape ∧ V.paint i j = .dot := by
  apply (h.dots i j).mp
  obtain ⟨hm,hp⟩ := (low h.mono).mp ha
  have hm' := U.shape.isLowerSet (Prod.mk_le_mk.mpr ⟨le_rfl,Nat.le_succ j⟩) hm
  have ht := h.mono i j i (j+1) le_rfl (Nat.le_succ _) hm
  refine ⟨hm',?_⟩
  have hr := h.one i j (j+1)
  cases he : U.paint i j <;> cases hf : U.paint i (j+1) <;>
    simp [he,hf,DRCSymbol.layerOrd] at ht hp hr ⊢

include h in
theorem Source.low_other : i < dotScolLen V j ↔ (i,j) ∈ V.shape ∧ V.paint i j = .dot := by
  rw [low h.other]
  have := h.none i j
  cases he : V.paint i j <;> simp [he,DRCSymbol.layerOrd] at this ⊢

theorem Source.matching (h : Source U V) : SameDots (crop U) (refill U V h.other) := by
  intro i j
  constructor
  · rintro ⟨hm,hp⟩
    have he : i < dotScolLen U (j+1) := by
      simp only [crop] at hp
      split at hp
      · assumption
      · exact (low h.mono).mpr ⟨YoungDiagram.mem_shiftLeft.mp hm,by rw [hp]; decide⟩
    exact ⟨(h.left_dot he).1,by simp [refill,he]⟩
  · rintro ⟨hm,hp⟩
    have he : i < dotScolLen U (j+1) := by
      by_contra hn
      simp only [refill,ite_eq_right hn] at hp
      split at hp
      · contradiction
      · rename_i hw
        exact hw (h.low_other.mpr ⟨hm,hp⟩)
    exact ⟨YoungDiagram.mem_shiftLeft.mpr ((low h.mono).mp he).1,by simp [crop,he]⟩

theorem Source.refill_s (h : Source U V) :
    (refill U V h.other).paint i j = .s ↔
      dotScolLen U (j+1) ≤ i ∧ (i,j) ∈ V.shape ∧ V.paint i j = .dot := by
  rw [← h.low_other]
  simp only [refill]
  split_ifs <;> simp_all [h.none i j]

theorem Source.refill_one (h : Source U V) : NoRepeat (refill U V h.other) .s := by
  have bound (i j k : ℕ) (hj : (refill U V h.other).paint i j = .s)
      (hk : (refill U V h.other).paint i k = .s) : k ≤ j := by
    obtain ⟨h₁,_⟩ := h.refill_s.mp hj
    obtain ⟨hm,he⟩ := (h.dots i k).mpr (h.refill_s.mp hk).2
    by_contra! hl
    have hi : i < dotScolLen U k := (low h.mono).mpr ⟨hm,by rw [he]; decide⟩
    exact (Nat.not_lt_of_ge h₁) (low_mono h.mono le_rfl hl hi)
  exact fun i j k hj hk ↦ le_antisymm (bound i k j hk hj) (bound i j k hj hk)

end PBP.Redistribute
