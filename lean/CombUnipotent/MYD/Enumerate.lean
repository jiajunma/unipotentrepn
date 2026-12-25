import CombUnipotent.MYD.CheckPaint

/-!
# Enumerating painted bipartitions of fixed shapes

The fixed-shape input of `standalone.py`'s `fill_drc` corresponds to
`PBP.enumerate`. Fill each side separately, pruning incompatible symbols
as soon as two boxes violate a layer, row or column condition. Use
`checkPaint` on the pairs to enforce all the PBP conditions.

The list order is internal. Membership, absence of duplicates and length
are proved for every root type and both empty and nonempty shapes.
-/

namespace PBP

namespace Enumeration

abbrev Cell := ℕ × ℕ

/-- Row-major order, using the lengths of the first column and row as bounds. -/
def boxes (μ : YoungDiagram) : List Cell :=
  ((List.range (μ.col 0).card) ×ˢ (List.range (μ.row 0).card)).filter (fun a ↦ a ∈ μ)

theorem mem_boxes (μ : YoungDiagram) (a : Cell) : a ∈ boxes μ ↔ a ∈ μ := by
  obtain ⟨i, j⟩ := a
  rw [boxes, List.mem_filter, List.mem_product, List.mem_range, List.mem_range,
    ← μ.colLen_eq_card, ← μ.rowLen_eq_card, decide_eq_true_eq]
  exact ⟨And.right, fun h ↦ ⟨⟨(YoungDiagram.mem_iff_lt_colLen.mp h).trans_le
    (μ.colLen_anti 0 j (Nat.zero_le j)), (YoungDiagram.mem_iff_lt_rowLen.mp h).trans_le
    (μ.rowLen_anti 0 i (Nat.zero_le i))⟩, h⟩⟩

theorem nodup_boxes (μ : YoungDiagram) : (boxes μ).Nodup :=
  (List.nodup_range.product List.nodup_range).filter _

def colors (γ : RootType) (s : Side) : List DRCSymbol :=
  [.dot, .s, .r, .c, .d].filter (fun x : DRCSymbol ↦ x.allowed γ s)

theorem mem_colors (γ : RootType) (s : Side) (x : DRCSymbol) :
    x ∈ colors γ s ↔ x.allowed γ s := by
  cases x <;> simp [colors]

/-- Early rejection only uses the original layer and repetition constraints. -/
abbrev Compatible (a b : Cell) (x y : DRCSymbol) : Prop :=
  (a ≤ b → x.layerOrd ≤ y.layerOrd) ∧
  (a.1 = b.1 → x = y → x ≠ .s ∧ x ≠ .r) ∧
  (a.2 = b.2 → x = y → x ≠ .c ∧ x ≠ .d)

/-- Fill one box at a time, rejecting incompatible partial fillings before
extending them further. Values outside the listed boxes default to dots. -/
def assignments (cs : List DRCSymbol) : List Cell → List (Cell → DRCSymbol)
  | [] => [fun _ ↦ .dot]
  | a :: as =>
    let choices := (cs ×ˢ assignments cs as).filter fun (x, f) ↦
      as.all fun b ↦ decide (Compatible a b x (f b))
    choices.map fun (x, f) ↦ Function.update f a x

theorem outside {cs : List DRCSymbol} {as : List Cell} {f : Cell → DRCSymbol}
    (hf : f ∈ assignments cs as) {b : Cell} (hb : b ∉ as) : f b = .dot := by
  induction as generalizing f with
  | nil => simp only [assignments, List.mem_singleton] at hf; rw [hf]
  | cons a as ih =>
    obtain ⟨⟨x, g⟩, h, rfl⟩ := List.mem_map.mp hf
    simp only [List.mem_cons, not_or] at hb
    change Function.update g a x b = .dot
    rw [Function.update_of_ne hb.1]
    exact ih (List.mem_product.mp (List.mem_of_mem_filter h)).2 hb.2

theorem mem_assignments {cs : List DRCSymbol} {as : List Cell} (hn : as.Nodup)
    (f : Cell → DRCSymbol) (hin : ∀ a ∈ as, f a ∈ cs) (hout : ∀ a ∉ as, f a = .dot)
    (h : ∀ a ∈ as, ∀ b ∈ as, a ≠ b → Compatible a b (f a) (f b)) :
    f ∈ assignments cs as := by
  induction as generalizing f with
  | nil =>
    rw [assignments, List.mem_singleton]
    exact funext fun b ↦ hout b (by simp)
  | cons a as ih =>
    obtain ⟨ha, hn⟩ := List.nodup_cons.mp hn
    have he {b} (hb : b ∈ as) : b ≠ a := by rintro rfl; contradiction
    have ht : Function.update f a .dot ∈ assignments cs as := by
      apply ih hn
      · intro b hb
        rw [Function.update_of_ne (he hb)]
        exact hin b (List.mem_cons_of_mem _ hb)
      · intro b hb
        by_cases hba : b = a
        · rw [hba, Function.update_self]
        · rw [Function.update_of_ne hba, hout b (by simp [hba, hb])]
      · intro b hb z hz hne
        rw [Function.update_of_ne (he hb), Function.update_of_ne (he hz)]
        exact h b (List.mem_cons_of_mem _ hb) z (List.mem_cons_of_mem _ hz) hne
    refine List.mem_map.mpr ⟨(f a, Function.update f a .dot),
      List.mem_filter.mpr ⟨List.mem_product.mpr ⟨hin a List.mem_cons_self, ht⟩, ?_⟩,
      (Function.update_idem _ _ _).trans (Function.update_eq_self _ _)⟩
    apply List.all_eq_true.mpr
    intro b hb
    apply decide_eq_true
    rw [Function.update_of_ne (he hb)]
    exact h a List.mem_cons_self b (List.mem_cons_of_mem _ hb) (he hb).symm

theorem nodup_assignments {cs : List DRCSymbol} {as : List Cell} (hc : cs.Nodup)
    (hn : as.Nodup) : (assignments cs as).Nodup := by
  induction as with
  | nil => simp [assignments]
  | cons a as ih =>
    obtain ⟨ha, hn⟩ := List.nodup_cons.mp hn
    apply ((hc.product (ih hn)).filter _).map_on
    rintro ⟨x, f⟩ hf ⟨y, g⟩ hg he
    change Function.update f a x = Function.update g a y at he
    apply Prod.ext
    · simpa using congrFun he a
    · have hf' := outside (List.mem_product.mp (List.mem_of_mem_filter hf)).2 ha
      have hg' := outside (List.mem_product.mp (List.mem_of_mem_filter hg)).2 ha
      change f = g
      funext b
      by_cases hb : b = a
      · rw [hb, hf', hg']
      · simpa [Function.update_of_ne hb] using congrFun he b

/-- Candidate paintings for one side, using only the allowed alphabet. -/
def candidates (γ : RootType) (s : Side) (μ : YoungDiagram) : List PaintedYoungDiagram :=
  (assignments (colors γ s) (boxes μ)).map fun f ↦
    PaintedYoungDiagram.onShape μ (fun i j ↦ f (i, j))

theorem shape_of_mem {γ : RootType} {s : Side} {μ : YoungDiagram} {D : PaintedYoungDiagram}
    (h : D ∈ candidates γ s μ) : D.shape = μ := by
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
  rfl

theorem mem_candidates (τ : PBP) (s : Side) (D : PaintedYoungDiagram)
    (hpaint : D.paint = paintBySide τ.P τ.Q s) (hsy : D.Symbols τ.γ s)
    (hm : D.layerMonotone)
    (hc : ∀ j i k, D.paint i j = .c → D.paint k j = .c → i = k)
    (hd : ∀ j i k, D.paint i j = .d → D.paint k j = .d → i = k) :
    D ∈ candidates τ.γ s D.shape := by
  refine List.mem_map.mpr ⟨fun a ↦ D.paint a.1 a.2, mem_assignments (nodup_boxes _) _ ?_ ?_ ?_,
    ((D.onShape_eq_iff _ _).mpr ⟨rfl, fun _ _ _ ↦ rfl⟩).symm⟩
  · exact fun a h ↦ (mem_colors _ _ _).mpr (hsy a ((mem_boxes _ a).mp h))
  · exact fun a h ↦ D.paint_outside _ _ (mt (mem_boxes _ a).mpr h)
  · rintro ⟨i, j⟩ _ ⟨k, l⟩ hb hn
    refine ⟨fun h ↦ hm i j k l h.1 h.2 ((mem_boxes _ _).mp hb), ?_, ?_⟩
    · rintro (rfl : i = k) (he : D.paint i j = D.paint i l)
      simp only [hpaint] at he ⊢
      exact ⟨fun hx ↦ hn (Prod.ext rfl (τ.row_s i s s j l hx (he.symm.trans hx)).2),
        fun hx ↦ hn (Prod.ext rfl (τ.row_r i s s j l hx (he.symm.trans hx)).2)⟩
    · rintro (rfl : j = l) (he : D.paint i j = D.paint k j)
      exact ⟨fun hx ↦ hn (Prod.ext (hc j i k hx (he.symm.trans hx)) rfl),
        fun hx ↦ hn (Prod.ext (hd j i k hx (he.symm.trans hx)) rfl)⟩

theorem nodup_candidates (γ : RootType) (s : Side) (μ : YoungDiagram) :
    (candidates γ s μ).Nodup := by
  have hc : (colors γ s).Nodup := List.Nodup.filter _ (by decide)
  apply (nodup_assignments hc (nodup_boxes μ)).map_on
  intro f hf g hg he
  funext a
  by_cases hm : a ∈ μ
  · have hp := congrArg (fun D : PaintedYoungDiagram ↦ D.paint a.1 a.2) he
    simpa [PaintedYoungDiagram.onShape, hm] using hp
  · have hn := mt (mem_boxes μ a).mp hm
    rw [outside hf hn, outside hg hn]

end Enumeration

open Enumeration

/-- All legal painted bipartitions of the specified type and shapes, without repetition. -/
def enumerate (γ : RootType) (P Q : YoungDiagram) : List PBP :=
  (candidates γ .L P ×ˢ candidates γ .R Q).filterMap (fun (A, B) ↦ checkPaint γ A B)

theorem mem_enumerate (γ : RootType) (P Q : YoungDiagram) (τ : PBP) :
    τ ∈ enumerate γ P Q ↔ τ.γ = γ ∧ τ.P.shape = P ∧ τ.Q.shape = Q := by
  rw [enumerate, List.mem_filterMap]
  constructor
  · rintro ⟨⟨A, B⟩, h, ht⟩
    obtain ⟨ha, hb⟩ := List.mem_product.mp h
    obtain ⟨hγ, rfl, rfl⟩ := (checkPaint_eq_some _ _ _ _).mp ht
    exact ⟨hγ, shape_of_mem ha, shape_of_mem hb⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨(τ.P, τ.Q), List.mem_product.mpr
      ⟨mem_candidates τ .L τ.P rfl τ.legal_of_pbp.1 τ.mono_P τ.col_c_P τ.col_d_P,
       mem_candidates τ .R τ.Q rfl τ.legal_of_pbp.2.1 τ.mono_Q τ.col_c_Q τ.col_d_Q⟩,
      (checkPaint_eq_some _ _ _ _).mpr ⟨rfl, rfl, rfl⟩⟩

theorem nodup_enumerate (γ : RootType) (P Q : YoungDiagram) : (enumerate γ P Q).Nodup := by
  apply ((nodup_candidates γ .L P).product (nodup_candidates γ .R Q)).filterMap
  rintro ⟨A, B⟩ ⟨A', B'⟩ τ h h'
  obtain ⟨_, rfl, rfl⟩ := (checkPaint_eq_some γ A B τ).mp h
  obtain ⟨_, rfl, rfl⟩ := (checkPaint_eq_some γ A' B' τ).mp h'
  rfl

theorem length_enumerate (γ : RootType) (P Q : YoungDiagram) :
    (enumerate γ P Q).length = Fintype.card (PBPSet γ P Q) := by
  classical
  rw [← List.toFinset_card_of_nodup (nodup_enumerate γ P Q)]
  letI : Fintype {τ : PBP // τ.γ = γ ∧ τ.P.shape = P ∧ τ.Q.shape = Q} :=
    instFintypePBPSet γ P Q
  exact (Fintype.card_of_subtype _ fun τ ↦ List.mem_toFinset.trans (mem_enumerate γ P Q τ)).symm

end PBP

example : (PBP.enumerate .D ⊥ ⊥).length = 1 := by decide +kernel

example : (PBP.enumerate .C (YoungDiagram.ofRowLens [1] (by decide))
    (YoungDiagram.ofRowLens [1] (by decide))).length = 4 := by decide +kernel

-- The first-column shift from heights (1,1) to (2,0) with a second left box.
example : (PBP.enumerate .C (YoungDiagram.ofRowLens [2] (by decide))
    (YoungDiagram.ofRowLens [1] (by decide))).length = 8 := by decide +kernel

example : (PBP.enumerate .C (YoungDiagram.ofRowLens [2, 1] (by decide)) ⊥).length = 8 := by
  decide +kernel
