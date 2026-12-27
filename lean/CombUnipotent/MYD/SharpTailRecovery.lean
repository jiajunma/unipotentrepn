import CombUnipotent.MYD.TailRecovery

/-! # Recovery without the row gap in Construction, Lemma 11.10

In a crossing the larger first coordinate must come from the minus branch.
Every term of the plus branch on this side must fail the chosen test.
This forces the second tail weights to be 0 and 1, or 1 and 2.
-/

namespace PBP
open BMSZ.Orbit.SYD ACResult
variable {τ σ : PBP} {L R A B : ACResult} {p : Bool}

private theorem excluded_plus (hl : L.Perm (τ.plusCycle A ++ τ.minusCycle A))
    (hr : R.Perm (σ.plusCycle B ++ σ.minusCycle B))
    (hlt : σ.paperTailSignature.1 < τ.paperTailSignature.1)
    (hp : (L.cut p).Perm (R.cut p)) : (τ.plusCycle A).cut p = [] := by
  by_contra he
  obtain ⟨r, ha, hv⟩ := cut_ne.mp he
  have hm := hl.mem_iff.mpr (List.mem_append_left _ ha)
  have hn := (cross hl hr hlt hm (cut_mem_transfer hp hm hv)).1
  have := plus_head ha
  have := minus_head hn
  omega

/-- Only the two smallest possible second weights can be confused. -/
theorem crossing_weights (ht : τ.HasTail)
    (hl : L.Perm (τ.plusCycle A ++ τ.minusCycle A)) (hA : A.truncPlus ≠ [])
    (hr : R.Perm (σ.plusCycle B ++ σ.minusCycle B))
    (hlt : σ.paperTailSignature.1 < τ.paperTailSignature.1)
    (hp : (L.cut p).Perm (R.cut p)) (ha : L.cut p ≠ []) :
    τ.paperTailSignature.1 = σ.paperTailSignature.1 + 1 ∧
    τ.paperTailSignature.2 = (if p then 0 else 1) ∧
    τ.epsilon = (if p then 1 else 0) := by
  have hz := excluded_plus hl hr hlt hp
  obtain ⟨r, hm, hv⟩ := cut_ne.mp ha
  obtain ⟨hu, hw⟩ := cross hl hr hlt hm (cut_mem_transfer hp hm hv)
  have := plus_head hw
  have := minus_head hu
  have hs : τ.paperTailSignature.1 = σ.paperTailSignature.1 + 1 := by omega
  refine ⟨hs, ?_⟩
  have hb : A.truncPlus.intermediate τ 0 ≠ [] := by simp [intermediate, hA]
  have hn := τ.paperTailSignature_nonneg
  have hd : τ.epsilon = 0 → 1 ≤ τ.paperTailSignature.2 := fun he ↦
    (paperTail_bounds ht ((epsilon_zero_iff_paperTailSymbol_d ht).mp he)).2.1
  rw [minusCycle] at hu
  rw [mark_family hu] at hv
  rw [plusCycle] at hz
  cases p
  · change 0 < (if τ.epsilon = 1 then -τ.paperTailSignature.2 else τ.paperTailSignature.2) at hv
    have he := (family_minus (A.truncPlus.intermediate τ 0) τ.paperTailSignature.1
      (τ.paperTailSignature.2 - 1) τ.epsilon).not.mp (not_not.mpr hz)
    have hh : ¬(0 ≤ τ.paperTailSignature.1 ∧ 1 ≤ τ.paperTailSignature.2 - 1 ∧ τ.epsilon = 0) :=
      fun h ↦ he ⟨hb, h⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    split at hv <;> omega
  · change 0 < τ.paperTailSignature.1 - 1 at hv
    have he := (family_plus (A.truncPlus.intermediate τ 0) τ.paperTailSignature.1
      (τ.paperTailSignature.2 - 1) τ.epsilon).not.mp (not_not.mpr hz)
    have hh : ¬(1 ≤ τ.paperTailSignature.1 ∧ 0 ≤ τ.paperTailSignature.2 - 1) :=
      fun h ↦ he ⟨hb, h⟩
    simp only [↓reduceIte]
    omega

end PBP

namespace DualPart
open BMSZ.Orbit BMSZ.Orbit.SYD
variable {dp : DualPart} {b p : Bool} {τ σ : PBP} {w v : PPSet}

/-- The hypotheses of Lemma 11.10 indexed by the chosen cut. The positive cut
allows zero, the negative cut must survive. -/
def SameCut (p : Bool) (τ : PBP) (w : PPSet) (σ : PBP) (v : PPSet) : Prop :=
  ((τ.cycle w).cut p).realize = ((σ.cycle v).cut p).realize ∧
    if p then τ.epsilon = σ.epsilon else ((τ.cycle w).cut p).realize ≠ 0

theorem SameCut.symm (hc : SameCut p τ w σ v) : SameCut p σ v τ w := by
  obtain ⟨he, hn⟩ := hc
  refine ⟨he.symm, ?_⟩
  cases p
  · exact fun h ↦ hn (he.trans h)
  · exact Eq.symm hn

theorem SameCut.epsilon (hc : SameCut p τ w σ v)
    (ht : BDInput dp τ w) (hs : BDInput dp σ v) : τ.epsilon = σ.epsilon := by
  cases p
  · have hn : (τ.cycle w).truncMinus.realize ≠ 0 := hc.2
    have hn' : (σ.cycle v).truncMinus.realize ≠ 0 := hc.symm.2
    exact (ht.minus_ne.mp (fun hh ↦ hn (by rw [hh]; rfl))).trans
      (hs.minus_ne.mp (fun hh ↦ hn' (by rw [hh]; rfl))).symm
  · exact hc.2

theorem SameCut.nonempty (hc : SameCut p τ w σ v) (ht : BDInput dp τ w)
    (hlt : σ.paperTailSignature.1 < τ.paperTailSignature.1) :
    (τ.cycle w).cut p ≠ [] := by
  intro he
  cases p
  · have hn : (τ.cycle w).truncMinus.realize ≠ 0 := hc.2
    exact hn (by rw [show (τ.cycle w).truncMinus = [] from he]; rfl)
  · have := (PBP.paperTailSignature_fst_zero_iff ht.tail).mpr (ht.plus_zero.mp he)
    have := σ.paperTailSignature_nonneg
    omega

/-- The gap is absent exactly at four consecutive equal positive rows. -/
theorem no_tailGap_iff (dp : DualPart) :
    ¬ TailGap dp ↔ row dp 2 = row dp 5 ∧ 0 < row dp 5 := by
  have := row_le dp (show 2 ≤ 3 by decide)
  have := row_le dp (show 3 ≤ 5 by decide)
  unfold TailGap
  omega

/-- Necessary conditions for unequal tails, with the larger first weight on the left. -/
structure BoundaryPair (dp : DualPart) (p : Bool) (τ σ : PBP) : Prop where
  tied : row dp 2 = row dp 5
  positive : 0 < row dp 5
  strict : p = false → row dp 2 < row dp 1
  bit : τ.epsilon = (if p then 1 else 0)
  left : τ.paperTailSignature =
    ((row dp 1 : ℤ) - (row dp 2 : ℤ) + (if p then 2 else 1), if p then 0 else 1)
  right : σ.paperTailSignature =
    ((row dp 1 : ℤ) - (row dp 2 : ℤ) + (if p then 1 else 0), if p then 1 else 2)

theorem BDParam.boundary (t : BDParam dp b τ w) (s : BDParam dp b σ v)
    (h : OrbitInput dp (bdLabel b)) (hn : b = true ∨ dp ≠ [])
    (hc : SameCut p τ w σ v) (hlt : σ.paperTailSignature.1 < τ.paperTailSignature.1) :
    BoundaryPair dp p τ σ := by
  have ht := t.input h hn
  have hs := s.input h hn
  have he := hc.epsilon ht hs
  have hp := t.cut_perm s h p hc.1
  have ha := hc.nonempty ht hlt
  have hg : ¬TailGap dp := fun hg ↦ (not_lt_of_ge (t.tail_le s h hn hg he hp ha)) hlt
  obtain ⟨h₂, h₅⟩ := (no_tailGap_iff dp).mp hg
  by_cases hh : FirstTie dp
  case neg =>
    obtain ⟨r, hr, hv⟩ := ACResult.cut_ne.mp ha
    exact (hlt.ne ((s.plain_mark h hn hh _ (ACResult.cut_mem_transfer hp hr hv)).symm.trans
      (t.plain_mark h hn hh _ hr))).elim
  obtain ⟨x, y, rest, rfl⟩ := hh
  have hl := t.split h τ.isDescent_descended τ.descended.isDescent_descended
  have hr := s.split h σ.isDescent_descended σ.descended.isDescent_descended
  obtain ⟨h₁, hq, hb⟩ := PBP.crossing_weights ht.tail hl.1 hl.2.1 hr.1 hlt hp ha
  have hs₁ : p = false → 1 ≤ σ.paperTailSignature.1 := by
    rintro rfl
    exact (PBP.paperTail_bounds hs.tail ((PBP.epsilon_zero_iff_paperTailSymbol_d hs.tail).mp
      (he.symm.trans hb))).1
  have hsum := τ.paperTailSignature_sum
  rw [(bd_step_numbers h t.paint τ.isDescent_descended τ.descended.isDescent_descended).1] at hsum
  have ht' := t.tail_sum s
  have hle := h.head_ge
  have hmod := h.head_mod.trans (h.row_mod y (by simp)).symm
  have hx : row (x :: y :: y :: rest) 1 = x := by rw [row, h.regular]; rfl
  have hy : row (x :: y :: y :: rest) 2 = y := by rw [row, h.regular]; rfl
  refine ⟨h₂, h₅, ?_, hb, ?_, ?_⟩
  · rintro rfl
    have := hs₁ rfl
    simp only [Bool.false_eq_true, ↓reduceIte] at hq
    omega
  all_goals
    rw [hx, hy, Prod.ext_iff]
    cases p <;> simp only [Bool.false_eq_true, ↓reduceIte] at hq ⊢ <;> omega

/-- The two cases in the paper, with every possible unequal pair made explicit. -/
theorem classify_cut (h : OrbitInput dp (bdLabel b)) (hn : b = true ∨ dp ≠ [])
    (t : BDParam dp b τ w) (s : BDParam dp b σ v) (hc : SameCut p τ w σ v) :
    τ.paperTailSignature = σ.paperTailSignature ∨
      BoundaryPair dp p τ σ ∨ BoundaryPair dp p σ τ := by
  rcases lt_trichotomy τ.paperTailSignature.1 σ.paperTailSignature.1 with hl | he | hl
  · exact .inr (.inr (s.boundary t h hn hc.symm hl))
  · have := t.tail_sum s
    exact .inl (Prod.ext he (by omega))
  · exact .inr (.inl (t.boundary s h hn hc hl))

/-- The two possible multisets differ by replacing a single r with a c. -/
theorem BoundaryPair.letters (ha : BoundaryPair dp p τ σ)
    (ht : τ.HasTail) (hs : σ.HasTail) (he : τ.epsilon = σ.epsilon) :
    .c ∉ τ.paperTailSymbols ∧ .c ∈ σ.paperTailSymbols ∧
      (DRCSymbol.c :: τ.paperTailSymbols).Perm (.r :: σ.paperTailSymbols) := by
  have hdc : 0 < τ.paperTailSymbols.count .d ↔ 0 < σ.paperTailSymbols.count .d := by
    rw [List.count_pos_iff, List.count_pos_iff, PBP.d_mem_iff ht, PBP.d_mem_iff hs, he]
  have hd : 0 < τ.paperTailSymbols.count .d ↔ τ.epsilon = 0 := by
    rw [List.count_pos_iff, PBP.d_mem_iff ht]
  have := ht.count_c
  have := hs.count_c
  have := ht.count_d
  have := hs.count_d
  have hb := ha.bit
  have hl := ha.left
  have hr := ha.right
  rw [PBP.paperTailSignature_counts, Prod.mk.injEq] at hl hr
  have hc : τ.paperTailSymbols.count .c = 0 ∧ σ.paperTailSymbols.count .c = 1 ∧
      τ.paperTailSymbols.count .r = σ.paperTailSymbols.count .r + 1 ∧
      τ.paperTailSymbols.count .s = σ.paperTailSymbols.count .s ∧
      τ.paperTailSymbols.count .d = σ.paperTailSymbols.count .d := by
    cases p <;> simp only [Bool.false_eq_true, ↓reduceIte] at hl hr hb <;> omega
  refine ⟨List.count_eq_zero.mp hc.1, List.count_pos_iff.mp (by omega), ?_⟩
  apply List.perm_iff_count.mpr
  intro a
  have h₁ := List.count_eq_zero.mpr τ.paperTail_no_dot
  have h₂ := List.count_eq_zero.mpr σ.paperTail_no_dot
  cases a <;> simp [h₁, h₂] <;> omega

/-- Given the paper's comparison, membership of c is necessary and sufficient
to recover both tail weights, hence also the entire tail multiset. -/
theorem lemma_11_10_iff (h : OrbitInput dp (bdLabel b)) (hn : b = true ∨ dp ≠ [])
    (t : BDParam dp b τ w) (s : BDParam dp b σ v) (hc : SameCut p τ w σ v) :
    τ.paperTailSignature = σ.paperTailSignature ↔
      (.c ∈ τ.paperTailSymbols ↔ .c ∈ σ.paperTailSymbols) := by
  have ht := t.input h hn
  have hs := s.input h hn
  have he := hc.epsilon ht hs
  refine ⟨fun ha ↦ (ht.tail.perm hs.tail ha he).mem_iff, fun hk ↦ ?_⟩
  rcases classify_cut h hn t s hc with ha | ha | ha
  · exact ha
  · obtain ⟨hu, hv, _⟩ := ha.letters ht.tail hs.tail he
    exact (hu (hk.mpr hv)).elim
  · obtain ⟨hu, hv, _⟩ := ha.letters hs.tail ht.tail he.symm
    exact (hu (hk.mp hv)).elim

theorem sameCut_perm_iff (h : OrbitInput dp (bdLabel b)) (hn : b = true ∨ dp ≠ [])
    (t : BDParam dp b τ w) (s : BDParam dp b σ v) (hc : SameCut p τ w σ v) :
    τ.paperTailSymbols.Perm σ.paperTailSymbols ↔
      (.c ∈ τ.paperTailSymbols ↔ .c ∈ σ.paperTailSymbols) := by
  have ht := t.input h hn
  have hs := s.input h hn
  rw [ht.tail.perm_iff hs.tail, and_iff_left (hc.epsilon ht hs)]
  exact lemma_11_10_iff h hn t s hc

/-- Positive cuts recover the tail for every d-ending painting. -/
theorem lemma_11_10_plus_d (h : OrbitInput dp (bdLabel b)) (hn : b = true ∨ dp ≠ [])
    (t : BDParam dp b τ w) (s : BDParam dp b σ v)
    (hp : (τ.cycle w).truncPlus.realize = (σ.cycle v).truncPlus.realize)
    (ht : τ.epsilon = 0) (hs : σ.epsilon = 0) :
    τ.paperTailSignature = σ.paperTailSignature := by
  have hc : SameCut true τ w σ v := ⟨hp, ht.trans hs.symm⟩
  rcases classify_cut h hn t s hc with ha | ha | ha
  · exact ha
  · have : τ.epsilon = 1 := ha.bit
    omega
  · have : σ.epsilon = 1 := ha.bit
    omega

/-- In the negative comparison it suffices to exclude a positive repeated
block starting at row two strictly below row one. -/
theorem lemma_11_10_minus (h : OrbitInput dp (bdLabel b)) (hn : b = true ∨ dp ≠ [])
    (t : BDParam dp b τ w) (s : BDParam dp b σ v)
    (hg : row dp 2 < row dp 1 → TailGap dp)
    (hm : (τ.cycle w).truncMinus.realize = (σ.cycle v).truncMinus.realize)
    (ha : (τ.cycle w).truncMinus.realize ≠ 0) :
    τ.paperTailSignature = σ.paperTailSignature := by
  have hc : SameCut false τ w σ v := ⟨hm, ha⟩
  rcases classify_cut h hn t s hc with he | he | he
  · exact he
  all_goals exact ((no_tailGap_iff dp).mpr ⟨he.tied, he.positive⟩ (hg (he.strict rfl))).elim

end DualPart
