import CombUnipotent.CountingProof.SelectedTag
import CombUnipotent.CountingProof.CMPrimitive

/-! # The two independent tests for a selected first pair

The tag read on the original left column is a test on the *tail* of the
descendant, independent of the tag of that descendant. Exchanging the two
B labels pairs the correct and incorrect predictions. -/

namespace DualPart.Counting

open SignatureCounts
variable {dp : DualPart} {x : ℕ} {w : PPSet} {τ ρ : PBP}

/-- In the metaplectic branch the refill on the right leaves every d in place. -/
theorem naiveM_first_d (hm : τ.γ = .M) :
    firstHas τ.descended.Q .d ↔ firstHas τ.Q .d := by
  have hs := τ.sourceL (by rw [hm]; rfl)
  have hd := τ.isDescent_descended
  have he : τ.descended.Q.shape = τ.Q.shape := by
    rw [hd.shapeQ, PBP.nextShapeQ, hm]; rfl
  constructor
  · rintro ⟨i,hi,hi'⟩
    refine ⟨i, he ▸ hi, ?_⟩
    rw [hd.paintQ _ _ hi, PBP.nextPaintQ, hm, PBP.descentPaintR_MB] at hi'
    split_ifs at hi'
    exact hi'
  · rintro ⟨i,hi,hi'⟩
    have hi'' : (i,0) ∈ τ.descended.Q.shape := he.symm ▸ hi
    have hn : τ.Q.paint i 0 ≠ .dot := by simp [hi']
    have hl : ¬ i < PBP.dotScolLen τ.P (0+1) := fun h ↦ hn (hs.left_dot h).2
    have hr : ¬ i < PBP.dotScolLen τ.Q 0 := fun h ↦ hn (hs.low_other.mp h).2
    refine ⟨i,hi'',?_⟩
    rw [hd.paintQ _ _ hi'', PBP.nextPaintQ, hm]
    simp only [PBP.descentPaintR_MB, ite_eq_right hl, ite_eq_right hr, hi']

/-- Reading (10.5) on the selected painting detects d on the *right* of
the actual descendant. -/
theorem cmDescend_M_original_c (hg : GoodParity dp .M) (hw : w ∈ selections dp .M)
    (hz : 0 ∈ w) (t : Paintings dp .M w) :
    firstHas t.val.P .c ↔ firstHas (cmDescend (b := true) hg hw t).Q .d :=
  (undoCM_M_first hg hw t hz).2.symm.trans
    (naiveM_first_d (τ := (undoCM (b := true) hg hw t).val)
      (undoCM (b := true) hg hw t).property.1).symm

/-- For a B painting, d in the first column of Q is the corrected tail test. -/
theorem firstHas_B_iff (ht : ρ ∈ bdList dp true w) :
    firstHas ρ.Q .d ↔ ρ.selectedSymbol = some .d := by
  have hb : PBP.IsB ρ.γ := by
    have he := (mem_bdList.mp ht).1
    cases h : ρ.γ <;> simp [h, BMSZ.Orbit.ordinary, bdLabel, PBP.IsB] at he ⊢
  have hs : ρ.HasTail := .inl ⟨hb, B_bound hb (mem_bdList.mp ht).2⟩
  have he (D : PaintedYoungDiagram) : D.hasDInCol0 = true ↔ firstHas D .d := by
    rw [PaintedYoungDiagram.hasDInCol0, decide_eq_true_eq]
    simp only [Finset.Nonempty,
      Finset.mem_filter, YoungDiagram.mem_cells, Prod.exists, firstHas]
    simp
  have hn : ¬ firstHas ρ.P .d := by
    rintro ⟨i,hi,hi'⟩
    have ha := ρ.sym_P i 0 hi
    rcases hb with h|h <;> simp [h,hi',DRCSymbol.allowed] at ha
  have hh : firstHas ρ.Q .d ↔ ρ.epsilon = 0 := by
    simp [PBP.epsilon, he, hn]
  rw [hh, ← hs.tailClass_d, class_eq_selected ht]
  unfold PBP.selectedSymbol wordClass
  cases h : ρ.selectedTail.argmax DRCSymbol.layerOrd with
  | none =>
    have hh' := List.argmax_eq_none.mp h
    rcases hb with hg|hg <;> simp [PBP.selectedTail,hg] at hh'
  | some v => cases v <;> simp

variable (h : OrbitInput (x :: dp) .M) (hw : w ∈ selections (x :: dp) .M)

/-- The literal test on the unshifted left column is precisely x_{τ′} = d. -/
theorem cmDescend_M_original_tail (hz : 0 ∈ w) (t : Paintings (x :: dp) .M w) :
    t.val.descended.γ = .Bminus ↔ (cmDescend (b := true) h.parity hw t).selectedSymbol = some .d :=
  (naiveM_tag (τ := t.val) t.property.1).1.trans ((cmDescend_M_original_c h.parity hw hz t).trans
    (firstHas_B_iff (cmDescend_mem (b := true) h hw t).1))

private theorem tagSwapB {v : PPSet} (ht : ρ ∈ bdList dp true v) :
    ∃ σ ∈ bdList dp true v, σ.P = ρ.P ∧ σ.Q = ρ.Q ∧ σ.γ ≠ ρ.γ := by
  change ρ ∈ atSelection dp .Bplus v ++ atSelection dp .Bminus v at ht
  rcases List.mem_append.mp ht with hp|hm
  · obtain ⟨hg,hh⟩ := (mem_atSelection ..).mp hp
    refine ⟨ρ.swapBplusBminus (.inl hg), List.mem_append.mpr
      (.inr ((mem_atSelection ..).mpr ⟨?_,hh⟩)), rfl, rfl, ?_⟩ <;>
      simp [PBP.swapBplusBminus,hg]
  · obtain ⟨hg,hh⟩ := (mem_atSelection ..).mp hm
    refine ⟨ρ.swapBplusBminus (.inr hg), List.mem_append.mpr
      (.inl ((mem_atSelection ..).mpr ⟨?_,hh⟩)), rfl, rfl, ?_⟩ <;>
      simp [PBP.swapBplusBminus,hg]

/-- Transport exchange of the two B labels along the strict-case bijection.
Each pair has the same two output diagrams and the same unshifted test. -/
theorem cmDescend_M_tag_pairs (hz : 0 ∈ w) :
    let f := cmDescend (b := true) h.parity hw
    ∃ g : Paintings (x :: dp) .M w → Paintings (x :: dp) .M w,
      Function.Involutive g ∧
      (∀ t, (f (g t)).P = (f t).P ∧ (f (g t)).Q = (f t).Q ∧ (f (g t)).γ ≠ (f t).γ) ∧
      (∀ t, (g t).val.descended.γ = t.val.descended.γ) ∧ ∀ t,
        ((f (g t)).γ = (g t).val.descended.γ ↔ (f t).γ ≠ t.val.descended.γ) := by
  intro f
  have he (t : Paintings (x :: dp) .M w) :
      ∃ u, (f u).P = (f t).P ∧ (f u).Q = (f t).Q ∧ (f u).γ ≠ (f t).γ := by
    obtain ⟨ρ,hρ,hp,hq,hn⟩ := tagSwapB (cmDescend_mem (b := true) h hw t).1
    obtain ⟨u,hu⟩ := (cmDescend_primitive (b := true) h hw).mpr
      ⟨hρ, .inl (Finset.mem_powerset.mp hw hz)⟩
    change f u = ρ at hu
    exact ⟨u,by rw [hu]; exact hp,by rw [hu]; exact hq,by rw [hu]; exact hn⟩
  choose g hg using he
  have hb (t : Paintings (x :: dp) .M w) : (f t).γ = .Bplus ∨ (f t).γ = .Bminus := by
    have ha := cmDescend_M_selected h.parity hw t hz
    exact (em _).symm.imp ha.2.mpr ha.1.mpr
  have hn (t : Paintings (x :: dp) .M w) : (g t).val.descended.γ = t.val.descended.γ := by
    have hc (u : Paintings (x :: dp) .M w) :
        firstHas u.val.P .c ↔ firstHas (f u).Q .d :=
      cmDescend_M_original_c h.parity hw hz u
    have hi := hc (g t)
    rw [(hg t).2.1, ← hc t] at hi
    have ha := naiveM_tag (τ := t.val) t.property.1
    have ha' := naiveM_tag (τ := (g t).val) (g t).property.1
    rw [hi] at ha'
    by_cases hh : firstHas t.val.P .c
    · exact (ha'.1.mpr hh).trans (ha.1.mpr hh).symm
    · exact (ha'.2.mpr hh).trans (ha.2.mpr hh).symm
  refine ⟨g, ?_, hg, hn, ?_⟩
  · intro t
    apply cmDescend_injective (b := true) h.parity hw
    refine PBP.ext'' ?_ ((hg (g t)).1.trans (hg t).1) ((hg (g t)).2.1.trans (hg t).2.1)
    change (f (g (g t))).γ = (f t).γ
    have h₁ := (hg t).2.2
    have h₂ := (hg (g t)).2.2
    have h₃ := hb t
    have h₄ := hb (g t)
    have h₅ := hb (g (g t))
    grind
  · intro t
    rw [hn]
    have ha := naiveM_tag (τ := t.val) t.property.1
    have h₁ := (hg t).2.2
    have h₂ := hb t
    have h₃ := hb (g t)
    clear hg hb hn
    by_cases hh : firstHas t.val.P .c
    · rw [ha.1.mpr hh]
      grind
    · rw [ha.2.mpr hh]
      grind

/-- Exactly half of a selected fibre would receive the wrong tag if (10.5)
were applied to the original painting. -/
theorem cmDescend_M_tag_failures (hz : 0 ∈ w) :
    2 * (Finset.univ.filter (fun t : Paintings (x :: dp) .M w ↦
      (cmDescend (b := true) h.parity hw t).γ ≠ t.val.descended.γ)).card =
        Fintype.card (Paintings (x :: dp) .M w) := by
  let p := fun t : Paintings (x :: dp) .M w ↦
    (cmDescend (b := true) h.parity hw t).γ = t.val.descended.γ
  obtain ⟨g,hg,_,_,he⟩ := cmDescend_M_tag_pairs h hw hz
  have hm : (Finset.univ.filter p).card = (Finset.univ.filter fun t ↦ ¬ p t).card := by
    refine Finset.card_bij' (fun t _ ↦ g t) (fun t _ ↦ g t) ?_ ?_ (fun t _ ↦ hg t) (fun t _ ↦ hg t)
    · exact fun t ht ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun hf ↦
        (he t).mp hf (Finset.mem_filter.mp ht).2⟩
    · exact fun t ht ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,(he t).mpr (Finset.mem_filter.mp ht).2⟩
  have hc := Finset.card_filter_add_card_filter_not (s := Finset.univ) p
  rw [hm,Finset.card_univ,← two_mul] at hc
  exact hc

/-- The shortcut is correct on a whole nonempty-input fibre exactly when
the first pair was not selected. -/
theorem cmDescend_M_tag_all_iff :
    (∀ t : Paintings (x :: dp) .M w,
      (cmDescend (b := true) h.parity hw t).γ = t.val.descended.γ) ↔ 0 ∉ w := by
  constructor
  · intro ha hz
    have hc := cmDescend_M_tag_failures h hw hz
    have hp := prop_10_12_positive (b := true) h hw
    have he : (Finset.univ.filter (fun t : Paintings (x :: dp) .M w ↦
        (cmDescend (b := true) h.parity hw t).γ ≠ t.val.descended.γ)).card = 0 :=
      Finset.card_filter_eq_zero_iff.mpr fun t _ ↦ not_not.mpr (ha t)
    rw [he,mul_zero] at hc
    exact hp.ne hc
  · intro hz t
    rw [cmDescend_of_absent (b := true) h.parity hw hz t]

/-- If only the tag is read before undoing the shift, keeping both diagrams
of (10.6), the resulting data determine the source exactly in the absent case. -/
theorem cmDescend_M_unshifted_injective_iff :
    let f := cmDescend (b := true) h.parity hw
    Function.Injective (fun t : Paintings (x :: dp) .M w ↦
      ((f t).P, (f t).Q, t.val.descended.γ)) ↔ 0 ∉ w := by
  intro f
  constructor
  · intro hi hz
    obtain ⟨g,_,hg,hn,_⟩ := cmDescend_M_tag_pairs h hw hz
    obtain ⟨t⟩ := Fintype.card_pos_iff.mp (prop_10_12_positive (b := true) h hw)
    obtain ⟨hp,hq,hd⟩ := hg t
    have he : g t = t := hi (Prod.ext hp (Prod.ext hq (hn t)))
    exact hd (congrArg (fun u ↦ (f u).γ) he)
  · intro hz t u he
    have ha := (cmDescend_M_tag_all_iff h hw).mpr hz
    obtain ⟨hp,hq,hn⟩ := (show (f t).P = (f u).P ∧ (f t).Q = (f u).Q ∧
        t.val.descended.γ = u.val.descended.γ from by simpa only [Prod.mk.injEq] using he)
    exact cmDescend_injective (b := true) h.parity hw
      (PBP.ext'' ((ha t).trans (hn.trans (ha u).symm)) hp hq)

end DualPart.Counting
