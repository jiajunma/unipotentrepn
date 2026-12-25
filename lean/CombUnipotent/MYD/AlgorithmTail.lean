import CombUnipotent.MYD.Algorithm
import CombUnipotent.MYD.Lemma11_1_b
import CombUnipotent.MYD.TailCorrection
import CombUnipotent.MYD.Prop11_5_AtomicDischarge

set_option backward.isDefEq.respectTransparency false

/-!
# Orthogonal inputs to the cycle algorithm

The first-column hypotheses in the corrected Lemma 11.3 follow from the
special shapes. In particular the tail counterexample occurs in the full
list of extended inputs. We also count actual inputs in the all-ones case.
-/

namespace DualPart

private theorem second_le_first (dp : DualPart) : row dp 2 ≤ row dp 1 := by
  have hs := (regular_sorted dp).pairwise
  unfold row
  generalize regular dp = xs at hs ⊢
  cases xs with
  | nil => exact le_rfl
  | cons x ys =>
    cases ys with
    | nil => exact Nat.zero_le _
    | cons y zs => exact (List.pairwise_cons.mp hs).1 y List.mem_cons_self

theorem special_first_B (dp : DualPart) {γ : RootType} (hg : γ = .Bplus ∨ γ = .Bminus) :
    (shapes dp γ ∅).1.colLen 0 = row dp 2 / 2 ∧
    (shapes dp γ ∅).2.colLen 0 = row dp 1 / 2 := by
  refine ⟨?_, shapes_first_B dp hg ∅⟩
  have h := shapes_pair dp γ ∅ 0
  rcases hg with rfl | rfl <;>
    simp [leftSlot, RootType.pairStart, oddRows, pairHeights] at h <;> exact h.1

theorem special_first_D (dp : DualPart) :
    (shapes dp .D ∅).1.colLen 0 = (row dp 1 + 1) / 2 ∧
    (shapes dp .D ∅).2.colLen 0 = (row dp 2 - 1) / 2 := by
  have h := shapes_pair dp .D ∅ 0
  simp [rightSlot, RootType.pairStart, oddRows, pairHeights] at h
  exact ⟨shapes_first_D dp ∅, h.2⟩

/-- No parity assumption is needed for the two column inequalities. -/
theorem hasTail_of_extended {dp : DualPart} {γ : RootType} {τ : PBP} {wp : PPSet}
    (h : (τ, wp) ∈ extended dp γ)
    (hg : (γ = .Bplus ∨ γ = .Bminus) ∨ (γ = .D ∧ 0 < row dp 1)) :
    τ.HasTail := by
  obtain ⟨_, ht, hp, hq⟩ := (mem_extended _ _ _ _).mp h
  have hs := second_le_first dp
  rw [PBP.HasTail, ht, hp, hq]
  rcases hg with hb | ⟨rfl, hd⟩
  · refine .inl ⟨hb, ?_⟩
    rw [(special_first_B dp hb).1, (special_first_B dp hb).2]
    omega
  · refine .inr ⟨rfl, ?_⟩
    rw [(special_first_D dp).1, (special_first_D dp).2]
    omega

/-- The two valid bottom-symbol equivalences in Lemma 11.3, for every list entry. -/
theorem computeAll_tail_iff {dp : DualPart} {γ : RootType} {τ : PBP} {wp : PPSet}
    {out : Option ACResult} (h : (τ, wp, out) ∈ computeAll dp γ)
    (hg : (γ = .Bplus ∨ γ = .Bminus) ∨ (γ = .D ∧ 0 < row dp 1)) :
    (τ.epsilon = 0 ↔ τ.paperTailSymbol = some .d) ∧
    (τ.paperTailSignature.1 = 0 ↔ τ.paperTailSymbol = some .s) ∧
    (τ.paperTailSignature.2 = 0 ↔ ∀ x ∈ τ.paperTailSymbols, x = .r) := by
  have ht := hasTail_of_extended ((mem_computeAll _ _ _ _ _).mp h).1 hg
  exact ⟨PBP.epsilon_zero_iff_paperTailSymbol_d ht, PBP.paperTailSignature_fst_zero_iff ht,
    τ.paperTailSignature_snd_zero_iff⟩

/-! ## Single-column cardinality in Lemma 11.1(b) -/

theorem primitivePairs_ones (n : ℕ) (γ : RootType) :
    primitivePairs (List.replicate n 1) γ = ∅ := by
  have h (i : ℕ) : row (List.replicate n 1) i ≤ 1 := by
    rw [row, regular_eq (replicate_one_sortedGE n) (by simp)]
    by_cases hi : i - 1 < (List.replicate n 1).length
    · simp [List.getD, List.getElem?_eq_getElem hi]
    · simp [List.getD, List.getElem?_eq_none (not_lt.mp hi)]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro k hk
  have hp := (mem_primitivePairs _ _ _).mp hk
  have := h (γ.pairStart k)
  omega

/-- Matching cardinalities of the two sets in 11.1(b), using the actual algorithm
list and its extra sign choice. This is the cardinality part of the bijection. -/
theorem length_computeAll_ones_D (m : ℕ) :
    (computeAll (List.replicate (2 * m + 2) 1) .D).length * 2 =
      Fintype.card (SignTargetSet (2 * m + 2)) := by
  rw [length_computeAll_D _ (replicate_one_sortedGE _) (replicate_one_all_odd _),
    tripleSum_countPBP_D_replicate_2_succ_succ, primitivePairs_ones, Finset.card_empty, pow_zero,
    SignTargetSet_card_pos (by omega)]
  omega

/-! ## Two full computations -/

private theorem empty_mem (dp : DualPart) (γ : RootType) :
    PPSet.IsPrimitiveFor ∅ γ (row dp) := by
  simp [PPSet.IsPrimitiveFor, PPSet.HasPair]

/-- The bottom-r counterexample is an actual extended input with a successful cycle. -/
theorem computeAll_D_sr :
    ∃ τ : PBP, (τ, ∅) ∈ extended [3, 1] .D ∧
      (τ, ∅, some [(1, [(2, -2)])]) ∈ computeAll [3, 1] .D ∧ τ.HasTail ∧
      τ.paperTailSymbols = [.s, .r] ∧ τ.paperTailSymbol = some .r ∧
      τ.paperTailSignature = (2, 2) := by
  let μ := YoungDiagram.ofColLens [2] (by decide)
  let P := PaintedYoungDiagram.onShape μ fun i _ ↦ if i = 0 then .s else .r
  let Q := PaintedYoungDiagram.onShape ⊥ fun _ _ ↦ .dot
  let τ := PBP.ofLegal .D P Q (by decide +kernel)
  have he : (τ, ∅) ∈ extended [3, 1] .D := by
    refine (mem_extended _ _ _ _).mpr ⟨empty_mem _ _, rfl, ?_, ?_⟩ <;>
      simp only [shapes, regular, List.mergeSort_eq_insertionSort] <;> rfl
  refine ⟨τ, he, (mem_computeAll _ _ _ _ _).mpr ⟨he, ?_⟩,
    hasTail_of_extended he (.inr ⟨rfl, ?_⟩), ?_⟩
  · decide +kernel
  · simp only [row, regular, List.mergeSort_eq_insertionSort]
    decide +kernel
  · have h : τ.paperTailSymbols = [.s, .r] := by
      have hn : ¬τ.correctD := by
        simp only [PBP.correctD, YoungDiagram.colLen_eq_card]
        decide +kernel
      rw [PBP.paperTailSymbols, show τ.γ = .D from rfl]
      simp only [if_neg hn]
      change (List.range τ.tailLen_D).map (fun i ↦ τ.P.paint (τ.Q.shape.colLen 0 + i) 0) = _
      simp only [PBP.tailLen_D, YoungDiagram.colLen_eq_card]
      decide +kernel
    rw [PBP.paperTailSymbol, PBP.paperTailSignature, h]
    decide +kernel

/-- The extra B symbol changes this tail from [s] to the multiset {c,s}. -/
theorem computeAll_Bplus_s :
    ∃ τ : PBP, (τ, ∅) ∈ extended [2] .Bplus ∧
      (τ, ∅, some [(1, [(1, -2)])]) ∈ computeAll [2] .Bplus ∧ τ.HasTail ∧
      τ.paperTailSymbols = [.c, .s] ∧ τ.paperTailSymbol = some .c ∧
      τ.paperTailSignature = (1, 3) := by
  let μ := YoungDiagram.ofColLens [1] (by decide)
  let P := PaintedYoungDiagram.onShape ⊥ fun _ _ ↦ .dot
  let Q := PaintedYoungDiagram.onShape μ fun _ _ ↦ .s
  let τ := PBP.ofLegal .Bplus P Q (by decide +kernel)
  have he : (τ, ∅) ∈ extended [2] .Bplus := by
    refine (mem_extended _ _ _ _).mpr ⟨empty_mem _ _, rfl, ?_, ?_⟩ <;>
      simp only [shapes, regular, List.mergeSort_eq_insertionSort] <;> rfl
  refine ⟨τ, he, (mem_computeAll _ _ _ _ _).mpr ⟨he, ?_⟩,
    hasTail_of_extended he (.inl (.inl rfl)), ?_⟩
  · decide +kernel
  · have h : τ.paperTailSymbols = [.c, .s] := by
      change τ.tailExtraB :: (List.range τ.tailLen_B).map
        (fun i ↦ τ.Q.paint (τ.P.shape.colLen 0 + i) 0) = _
      simp only [PBP.tailExtraB, PBP.tailLen_B, YoungDiagram.colLen_eq_card]
      decide +kernel
    rw [PBP.paperTailSymbol, PBP.paperTailSignature, h]
    decide +kernel

end DualPart

/-! ## The D signature after two checked descents, including the correction -/

namespace PBP

private def cellSum (D : PaintedYoungDiagram) : ℤ × ℤ :=
  ∑ z ∈ D.shape.cells, (D.paint z.1 z.2).tailContrib

private abbrev IsB (γ : RootType) : Prop := γ = .Bplus ∨ γ = .Bminus

private def tag (γ : RootType) : ℤ × ℤ :=
  if γ = .Bplus then (1, 0) else if γ = .Bminus then (0, 1) else 0

private theorem cellSum_orthogonal (τ : PBP) (hγ : IsB τ.γ ∨ τ.γ = .D) :
    cellSum τ.P + cellSum τ.Q + tag τ.γ = ((τ.signature.1 : ℤ), (τ.signature.2 : ℤ)) := by
  have fst (x : DRCSymbol) : x.tailContrib.1 =
      (if x = .dot then 1 else 0) + 2 * (if x = .r then 1 else 0) +
      (if x = .c then 1 else 0) + (if x = .d then 1 else 0) := by cases x <;> decide
  have snd (x : DRCSymbol) : x.tailContrib.2 =
      (if x = .dot then 1 else 0) + 2 * (if x = .s then 1 else 0) +
      (if x = .c then 1 else 0) + (if x = .d then 1 else 0) := by cases x <;> decide
  ext <;> simp only [cellSum, Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum, fst, snd,
    Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole] <;>
    rcases hγ with (hg | hg) | hg <;>
    simp [signature, hg, tag, PaintedYoungDiagram.countSym] <;> ring

private theorem cellSum_signature (τ : PBP) (hγ : τ.γ = .D) :
    cellSum τ.P + cellSum τ.Q = ((τ.signature.1 : ℤ), (τ.signature.2 : ℤ)) := by
  simpa [hγ, tag] using cellSum_orthogonal τ (.inr hγ)

private theorem cellSum_split (D : PaintedYoungDiagram) :
    cellSum D = (∑ i ∈ Finset.range (D.shape.colLen 0), (D.paint i 0).tailContrib) +
      ∑ z ∈ D.shape.shiftLeft.cells, (D.paint z.1 (z.2 + 1)).tailContrib := by
  rw [cellSum, ← Finset.sum_filter_add_sum_filter_not _ (fun z ↦ z.2 = 0)]
  congr 1
  · symm
    refine Finset.sum_bij (fun i _ ↦ (i, 0)) ?_ ?_ ?_ (by intros; rfl)
    · intro i hi
      exact Finset.mem_filter.mpr ⟨(YoungDiagram.mem_cells _).mpr
        (YoungDiagram.mem_iff_lt_colLen.mpr (Finset.mem_range.mp hi)), rfl⟩
    · simp
    · rintro ⟨i, j⟩ h
      obtain ⟨h, (rfl : j = 0)⟩ := Finset.mem_filter.mp h
      exact ⟨i, Finset.mem_range.mpr (YoungDiagram.mem_iff_lt_colLen.mp
        ((YoungDiagram.mem_cells _).mp h)), rfl⟩
  · symm
    refine Finset.sum_bij (fun z _ ↦ (z.1, z.2 + 1)) ?_ ?_ ?_ (by intros; rfl)
    · rintro ⟨i, j⟩ hij
      simpa [YoungDiagram.mem_shiftLeft] using hij
    · simp [Prod.ext_iff]
    · rintro ⟨i, _ | j⟩ h
      · simp at h
      · exact ⟨(i, j), by simpa [YoungDiagram.mem_shiftLeft] using h, rfl⟩

private theorem right_dot_D {τ : PBP} (hg : τ.γ = .D) {i j : ℕ}
    (h : (i, j) ∈ τ.Q.shape) : τ.Q.paint i j = .dot := by
  simpa [hg, DRCSymbol.allowed] using τ.sym_Q i j h

private theorem firstColumns_D {τ : PBP} (hg : τ.γ = .D) :
    (∑ i ∈ Finset.range (τ.P.shape.colLen 0), (τ.P.paint i 0).tailContrib) +
    (∑ i ∈ Finset.range (τ.Q.shape.colLen 0), (τ.Q.paint i 0).tailContrib) =
    (2 * (τ.Q.shape.colLen 0 : ℤ), 2 * (τ.Q.shape.colLen 0 : ℤ)) + τ.tailSignature_D := by
  have htop (i : ℕ) (hi : i < τ.Q.shape.colLen 0) :
      τ.P.paint i 0 = .dot ∧ τ.Q.paint i 0 = .dot := by
    have hm := YoungDiagram.mem_iff_lt_colLen.mpr hi
    have hd := right_dot_D hg hm
    exact ⟨((τ.dot_match i 0).mpr ⟨hm, hd⟩).2, hd⟩
  have hle := (Q_colLen_le_dotScolLen_of_D τ hg 0).trans (dotScolLen_le_colLen τ.P τ.mono_P 0)
  have hc (D : PaintedYoungDiagram)
      (h : ∀ i < τ.Q.shape.colLen 0, D.paint i 0 = .dot) :
      (∑ i ∈ Finset.range (τ.Q.shape.colLen 0), (D.paint i 0).tailContrib) =
        ((τ.Q.shape.colLen 0 : ℤ), (τ.Q.shape.colLen 0 : ℤ)) := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ DRCSymbol.dot.tailContrib)
      (fun i hi ↦ by rw [h i (Finset.mem_range.mp hi)])]
    ext <;> simp [DRCSymbol.tailContrib]
  have hsplit := Finset.sum_range_add (fun i ↦ (τ.P.paint i 0).tailContrib)
    (τ.Q.shape.colLen 0) (τ.P.shape.colLen 0 - τ.Q.shape.colLen 0)
  rw [Nat.add_sub_of_le hle] at hsplit
  rw [hsplit, hc _ (fun i hi ↦ (htop i hi).1), hc _ (fun i hi ↦ (htop i hi).2)]
  rw [Finset.sum_eq_fold]
  change _ + τ.tailSignature_D + _ = _
  ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring

private theorem low_iff {D : PaintedYoungDiagram} (hm : D.layerMonotone) {i j : ℕ}
    (h : (i, j) ∈ D.shape) :
    i < dotScolLen D j ↔ (D.paint i j).layerOrd ≤ 1 := by
  refine ⟨fun hi ↦ ?_, fun he ↦ ?_⟩
  · rw [dotScolLen_eq_dotSdiag_colLen D hm] at hi
    exact layerOrd_le_one_of_lt_dotSdiag_colLen D hm hi
  · exact lt_of_not_ge fun hn ↦ (layerOrd_gt_one_of_ge_dotScolLen D hm hn h).not_ge he

private theorem twoShapes {τ υ ρ : PBP} (hg : τ.γ = .D)
    (h : τ.IsDescent υ) (k : υ.IsDescent ρ) :
    υ.γ = .C ∧ ρ.γ = .D ∧ υ.P.shape = τ.P.shape.shiftLeft ∧ υ.Q.shape = τ.Q.shape ∧
      ρ.P.shape = τ.P.shape.shiftLeft ∧ ρ.Q.shape = τ.Q.shape.shiftLeft := by
  have hc : υ.γ = .C := by simp [h.label, nextType, hg, descentType]
  have hd : ρ.γ = .D := by simp [k.label, nextType, hc, descentType]
  simp [hc, hd, h.shapeP, h.shapeQ, k.shapeP, k.shapeQ, nextShapeP, nextShapeQ, hg, descentSide]

/-- The only possible change beyond deleting a column on each side is the c to r
at the boundary recorded by the correction in the D descent. -/
theorem twoStep_paint_D {τ υ ρ : PBP} (hg : τ.γ = .D)
    (h : τ.IsDescent υ) (k : υ.IsDescent ρ) {i j : ℕ} (hm : (i, j) ∈ ρ.P.shape) :
    ρ.P.paint i j = if τ.correctD ∧ (i, j) = (τ.Q.shape.colLen 0, 0) then .r
      else τ.P.paint i (j + 1) := by
  obtain ⟨hc, _, hP, hQ, kP, _⟩ := twoShapes hg h k
  have hu : (i, j) ∈ υ.P.shape := by rwa [hP, ← kP]
  have ht : (i, j + 1) ∈ τ.P.shape := YoungDiagram.mem_shiftLeft.mp (kP ▸ hm)
  have exe : (τ.correctD ∧ i = τ.P.shape.colLen 1 - 1 ∧ j = 0) ↔
      (τ.correctD ∧ (i, j) = (τ.Q.shape.colLen 0, 0)) := by
    refine and_congr_right fun hcor ↦ ?_
    rw [show τ.P.shape.colLen 1 = τ.Q.shape.colLen 0 + 1 from hcor.1, Nat.add_sub_cancel,
      Prod.mk.injEq]
  rw [k.paintP i j hm]
  simp only [nextPaintP, hc, descentPaintL_CD, hQ, low_iff υ.mono_P hu, h.paintP i j hu]
  simp only [hg, descentPaintL_DC, low_iff τ.mono_P ht, exe]
  by_cases hs : τ.correctD ∧ (i, j) = (τ.Q.shape.colLen 0, 0)
  · obtain ⟨he, hpair⟩ := hs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    have hn := (τ.Q.shape.colLen_anti 0 1 (by decide)).not_gt
    simp [he, hn, DRCSymbol.layerOrd]
  · have dot : i < τ.Q.shape.colLen (j + 1) ↔ τ.P.paint i (j + 1) = .dot := by
      rw [← YoungDiagram.mem_iff_lt_colLen]
      exact ⟨fun hm ↦ ((τ.dot_match i _).mpr ⟨hm, right_dot_D hg hm⟩).2,
        fun hp ↦ ((τ.dot_match i _).mp ⟨ht, hp⟩).1⟩
    simp only [if_neg hs, dot]
    cases τ.P.paint i (j + 1) <;> decide

private theorem left_change {τ υ ρ : PBP} (hg : τ.γ = .D)
    (h : τ.IsDescent υ) (k : υ.IsDescent ρ) :
    (∑ z ∈ τ.P.shape.shiftLeft.cells, (τ.P.paint z.1 (z.2 + 1)).tailContrib) - cellSum ρ.P =
      if τ.correctD then (-1, 1) else 0 := by
  obtain ⟨_, _, _, _, hp, _⟩ := twoShapes hg h k
  rw [← hp, cellSum, ← Finset.sum_sub_distrib]
  by_cases he : τ.correctD
  · have hm : (τ.Q.shape.colLen 0, 0) ∈ ρ.P.shape := by
      rw [hp, YoungDiagram.mem_shiftLeft, YoungDiagram.mem_iff_lt_colLen,
        show τ.P.shape.colLen (0 + 1) = τ.Q.shape.colLen 0 + 1 from he.1]
      exact Nat.lt_succ_self _
    rw [if_pos he, Finset.sum_eq_single_of_mem _ ((YoungDiagram.mem_cells _).mpr hm)]
    · have hc := he.2.2.1
      rw [show τ.P.shape.colLen 1 = τ.Q.shape.colLen 0 + 1 from he.1, Nat.add_sub_cancel] at hc
      change (τ.P.paint (τ.Q.shape.colLen 0) 1).tailContrib -
        (ρ.P.paint (τ.Q.shape.colLen 0) 0).tailContrib = _
      rw [hc, twoStep_paint_D hg h k hm, if_pos ⟨he, rfl⟩]
      decide
    · rintro ⟨i, j⟩ hij hne
      rw [twoStep_paint_D hg h k ((YoungDiagram.mem_cells _).mp hij),
        if_neg (fun he ↦ hne he.2), sub_self]
  · rw [if_neg he]
    apply Finset.sum_eq_zero
    rintro ⟨i, j⟩ hij
    rw [twoStep_paint_D hg h k ((YoungDiagram.mem_cells _).mp hij),
      if_neg (fun hh ↦ he hh.1), sub_self]

/-- D case of the signature in (11.7)/(11.9), expressed using the actual height
of the right first column. The exceptional correction moves one unit between
the two coordinates, in opposite directions in the tail and in the smaller PBP. -/
theorem twoStep_signature_D {τ υ ρ : PBP} (hg : τ.γ = .D)
    (h : τ.IsDescent υ) (k : υ.IsDescent ρ) :
    ((τ.signature.1 : ℤ), (τ.signature.2 : ℤ)) =
      (2 * (τ.Q.shape.colLen 0 : ℤ), 2 * (τ.Q.shape.colLen 0 : ℤ)) +
      ((ρ.signature.1 : ℤ), (ρ.signature.2 : ℤ)) + τ.paperTailSignature := by
  obtain ⟨_, hd, _, _, _, hq⟩ := twoShapes hg h k
  have hr : (∑ z ∈ τ.Q.shape.shiftLeft.cells, (τ.Q.paint z.1 (z.2 + 1)).tailContrib) =
      cellSum ρ.Q := by
    rw [← hq, cellSum]
    apply Finset.sum_congr rfl
    rintro ⟨i, j⟩ hij
    have hm := (YoungDiagram.mem_cells _).mp hij
    rw [right_dot_D hd hm, right_dot_D hg (YoungDiagram.mem_shiftLeft.mp (hq ▸ hm))]
  have hl := sub_eq_iff_eq_add.mp (left_change hg h k)
  rw [← cellSum_signature τ hg, ← cellSum_signature ρ hd, cellSum_split τ.P, cellSum_split τ.Q,
    add_add_add_comm, firstColumns_D hg, hl, hr, τ.paperTailSignature_D hg]
  split <;> abel


/-- The two consecutive determinant twists agree with the full-tail exponent
without assuming a signature relation as an additional hypothesis. -/
theorem twoStep_twist_D {τ υ ρ : PBP} (hg : τ.γ = .D)
    (h : τ.IsDescent υ) (k : υ.IsDescent ρ) (E : ILS) :
    ILS.charTwistCM (ILS.charTwistCM E (((ρ.signature.1 : ℤ) - ρ.signature.2) / 2))
      (((τ.signature.1 : ℤ) - τ.signature.2) / 2) = ILS.charTwistCM E τ.paperGammaTau := by
  have hs := twoStep_signature_D hg h k
  have hd := ρ.signature_sum_D (twoShapes hg h k).2.1
  have hp := congrArg Prod.fst hs
  have hq := congrArg Prod.snd hs
  simp only [Prod.fst_add, Prod.snd_add] at hp hq
  exact τ.paperGammaTau_D_two_step E _ _ _ _ (by omega) (by omega)


end PBP

namespace DualPart

/-- The D signature at the partition input. The diagonal offset is written in
terms of the second row of the dual partition, without introducing a BV orbit. -/
theorem computeAll_twoStep_D {dp : DualPart} {τ υ ρ : PBP} {wp : PPSet}
    {out : Option ACResult} (hm : (τ, wp, out) ∈ computeAll dp .D)
    (h : τ.IsDescent υ) (k : υ.IsDescent ρ) :
    let z : ℤ := 2 * (((row dp 2 - 1) / 2 : ℕ) : ℤ)
    ((τ.signature.1 : ℤ), (τ.signature.2 : ℤ)) =
      (z, z) + ((ρ.signature.1 : ℤ), (ρ.signature.2 : ℤ)) + τ.paperTailSignature := by
  obtain ⟨_, hg, _, hq⟩ := (mem_extended _ _ _ _).mp ((mem_computeAll _ _ _ _ _).mp hm).1
  have hs := PBP.twoStep_signature_D hg h k
  rw [hq, (special_first_D dp).2] at hs
  exact hs

end DualPart

namespace PBP

private theorem twoShapesB {τ υ ρ : PBP} (hg : IsB τ.γ)
    (h : τ.IsDescent υ) (k : υ.IsDescent ρ) :
    υ.γ = .M ∧ IsB ρ.γ ∧ υ.P.shape = τ.P.shape ∧ υ.Q.shape = τ.Q.shape.shiftLeft ∧
      ρ.P.shape = τ.P.shape.shiftLeft ∧ ρ.Q.shape = τ.Q.shape.shiftLeft := by
  have hc : υ.γ = .M := by
    rcases hg with he | he <;> simp [h.label, nextType, he, descentType]
  have hd : IsB ρ.γ := by
    rw [k.label, nextType, dif_pos hc, descentType_M]
    split <;> simp [IsB]
  refine ⟨hc, hd, ?_⟩
  rcases hg with he | he <;>
    simp [h.shapeP, h.shapeQ, k.shapeP, k.shapeQ, nextShapeP, nextShapeQ, he, hc, descentSide]

private theorem c_boundary {τ : PBP} {i j : ℕ}
    (he : τ.P.paint i j = .c) :
    ¬i < dotScolLen τ.Q (j + 1) := by
  intro hi
  have hn := YoungDiagram.mem_iff_lt_colLen.mpr
    (hi.trans_le (dotScolLen_le_colLen τ.Q τ.mono_Q (j + 1)))
  have hb := (low_iff τ.mono_Q hn).mp hi
  have hl := τ.mono_Q i j i (j + 1) le_rfl (Nat.le_succ j) hn
  have hx : τ.Q.paint i j ≠ .dot := by
    intro hd
    have hq := τ.Q.shape.isLowerSet (Prod.mk_le_mk.mpr ⟨le_rfl, Nat.le_succ j⟩) hn
    have := ((τ.dot_match i j).mpr ⟨hq, hd⟩).2
    simp [he] at this
  have hs : τ.Q.paint i j = .s ∧ τ.Q.paint i (j + 1) = .s := by
    revert hb hl hx
    cases τ.Q.paint i j <;> cases τ.Q.paint i (j + 1) <;> decide
  have := (τ.row_s i .R .R j (j + 1) hs.1 hs.2).2
  omega

private theorem bm_left {τ υ : PBP} (hg : IsB τ.γ) (h : τ.IsDescent υ)
    {i j : ℕ} (hm : (i, j) ∈ υ.P.shape) :
    υ.P.paint i j = .c ↔ τ.P.paint i j = .c ∧
      ¬ (τ.γ = .Bplus ∧ τ.correctB ∧ i = τ.P.shape.colLen 0 - 1 ∧ j = 0) := by
  have hp : υ.P.shape = τ.P.shape := by
    rcases hg with he | he <;> simp [h.shapeP, nextShapeP, he, descentSide]
  have ht : (i, j) ∈ τ.P.shape := hp ▸ hm
  rw [h.paintP i j hm]
  by_cases he : τ.P.paint i j = .c
  · have hn := c_boundary he
    rcases hg with hb | hb <;>
      simp [nextPaintP, hb, descentPaintL_BM, hn, low_iff τ.mono_P ht, he, DRCSymbol.layerOrd]
  · rcases hg with hb | hb <;> simp [nextPaintP, hb, descentPaintL_BM, he] <;> grind

/-- Double descent in B removes a column on each side and preserves every
remaining painted cell. The correction can change the resulting B label. -/
theorem twoStep_paint_B {τ υ ρ : PBP} (hg : τ.γ = .Bplus ∨ τ.γ = .Bminus)
    (h : τ.IsDescent υ) (k : υ.IsDescent ρ) :
    (∀ i j, (i, j) ∈ ρ.P.shape → ρ.P.paint i j = τ.P.paint i (j + 1)) ∧
    (∀ i j, (i, j) ∈ ρ.Q.shape → ρ.Q.paint i j = τ.Q.paint i (j + 1)) := by
  obtain ⟨hc, hd, hP, hQ, kP, kQ⟩ := twoShapesB hg h k
  have left (i j : ℕ) (hm : (i, j) ∈ ρ.P.shape) :
      ρ.P.paint i j = τ.P.paint i (j + 1) := by
    have ht := YoungDiagram.mem_shiftLeft.mp (kP ▸ hm)
    have hu : (i, j + 1) ∈ υ.P.shape := hP.symm ▸ ht
    have hv := υ.sym_P i (j + 1) hu
    have hb := bm_left hg h hu

    simp [hc, DRCSymbol.allowed] at hv
    simp at hb
    have hh : τ.P.paint i (j + 1) = .dot ∨ τ.P.paint i (j + 1) = .c :=
      or_iff_not_imp_left.mpr (τ.P_nonDot_eq_c_of_B hg i _ ht)
    rw [k.paintP i j hm]
    simp only [nextPaintP, hc, descentPaintL_MB, low_iff υ.mono_P hu]
    rcases hv with he | he | he <;> rw [he] at hb ⊢ <;> simp [DRCSymbol.layerOrd] at hb ⊢ <;>
      grind
  refine ⟨left, ?_⟩
  intro i j hm
  have ht := YoungDiagram.mem_shiftLeft.mp (kQ ▸ hm)
  have hu : (i, j) ∈ υ.Q.shape := by rwa [hQ, ← kQ]
  have dot : i < dotScolLen υ.P (j + 1) ↔ τ.Q.paint i (j + 1) = .dot := by
    have hs : (i, j) ∈ ρ.P.shape ↔ (i, j + 1) ∈ τ.P.shape := by
      rw [kP, YoungDiagram.mem_shiftLeft]
    have he : i < dotScolLen υ.P (j + 1) ↔ ρ.Q.paint i j = .dot := by
      constructor
      · intro hi
        have hp : (i, j) ∈ ρ.P.shape := hs.mpr (hP ▸ YoungDiagram.mem_iff_lt_colLen.mpr
          (hi.trans_le (dotScolLen_le_colLen υ.P υ.mono_P _)))
        exact ((ρ.dot_match i j).mp ⟨hp, by
          simp [k.paintP i j hp, nextPaintP, hc, descentPaintL_MB, hi]⟩).2
      · intro he
        have ⟨hp, hd⟩ := (ρ.dot_match i j).mpr ⟨hm, he⟩
        by_contra hn
        have hj : (i, j + 1) ∈ υ.P.shape := hP.symm ▸ hs.mp hp
        simp [k.paintP i j hp, nextPaintP, hc, descentPaintL_MB, hn,
          paint_ne_dot_of_ge_dotScolLen υ.P υ.mono_P (not_lt.mp hn) hj] at hd
    rw [he]
    constructor
    · intro he
      obtain ⟨hp, hd⟩ := (ρ.dot_match i j).mpr ⟨hm, he⟩
      exact ((τ.dot_match i _).mp ⟨hs.mp hp, (left i j hp).symm.trans hd⟩).2
    · intro he
      obtain ⟨hp, hd⟩ := (τ.dot_match i _).mpr ⟨ht, he⟩
      exact ((ρ.dot_match i _).mp ⟨hs.mpr hp, (left i j (hs.mpr hp)).trans hd⟩).2
  rw [k.paintQ i j hm]
  simp only [nextPaintQ, hc, descentPaintR_MB, dot, low_iff υ.mono_Q hu, h.paintQ i j hu]
  rcases hg with hg | hg <;>
    simp only [hg, descentPaintR_BM, low_iff τ.mono_Q ht] <;>
    cases τ.Q.paint i (j + 1) <;> decide

private def boundary (τ : PBP) : DRCSymbol :=
  if τ.P.shape.colLen 0 = 0 then .dot else τ.Q.paint (τ.P.shape.colLen 0 - 1) 0

private theorem upper_dot_B {τ : PBP} (hg : IsB τ.γ) {i : ℕ} (hi : i + 1 < τ.P.shape.colLen 0) :
    τ.P.paint i 0 = .dot := by
  have hm := YoungDiagram.mem_iff_lt_colLen.mpr hi
  by_contra hn
  have hc := τ.P_nonDot_eq_c_of_B hg i 0 (YoungDiagram.mem_iff_lt_colLen.mpr (by omega)) hn
  have hb : τ.P.paint (i + 1) 0 ≠ .dot := by
    intro hd
    have h := τ.mono_P i 0 (i + 1) 0 (Nat.le_succ _) le_rfl hm
    simp [hc, hd, DRCSymbol.layerOrd] at h
  exact (Nat.ne_of_lt (Nat.lt_succ_self _))
    (τ.col_c_P 0 i (i + 1) hc (τ.P_nonDot_eq_c_of_B hg _ _ hm hb))

private theorem tag_boundary {τ υ ρ : PBP} (hg : IsB τ.γ)
    (h : τ.IsDescent υ) (k : υ.IsDescent ρ) (hl : τ.P.shape.colLen 0 ≤ τ.Q.shape.colLen 0) :
    τ.boundary.tailContrib + tag τ.γ = τ.tailExtraB.tailContrib + tag ρ.γ := by
  obtain ⟨hc, _, hP, _⟩ := twoShapesB hg h k
  have hb : (υ.P.shape.cells.filter
      (fun z ↦ z.2 = 0 ∧ υ.P.paint z.1 z.2 = .c)).Nonempty ↔
      τ.boundary ≠ .dot ∧ ¬ (τ.γ = .Bplus ∧ τ.correctB) := by
    constructor
    · rintro ⟨⟨i, j⟩, hm⟩
      obtain ⟨hm, (rfl : j = 0), he⟩ := Finset.mem_filter.mp hm
      have hp := (YoungDiagram.mem_cells _).mp hm
      obtain ⟨hpC, hn⟩ := (bm_left hg h hp).mp he
      have hi := YoungDiagram.mem_iff_lt_colLen.mp (hP ▸ hp)
      have hlast : i = τ.P.shape.colLen 0 - 1 := by
        by_contra ht
        have := upper_dot_B hg (i := i) (by omega)
        simp [this] at hpC
      refine ⟨?_, fun hh ↦ hn ⟨hh.1, hh.2, hlast, rfl⟩⟩
      rw [boundary, if_neg (by omega), ← hlast]
      intro hd
      have he := ((τ.dot_match i 0).mpr
        ⟨YoungDiagram.mem_iff_lt_colLen.mpr (hi.trans_le hl), hd⟩).2
      simp [he] at hpC
    · rintro ⟨hn, ht⟩
      have hpos : 0 < τ.P.shape.colLen 0 := by
        by_contra! hz
        simp [boundary, Nat.eq_zero_of_le_zero hz] at hn
      rw [boundary, if_neg hpos.ne'] at hn
      have hp : (τ.P.shape.colLen 0 - 1, 0) ∈ τ.P.shape :=
        YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
      have hu : (τ.P.shape.colLen 0 - 1, 0) ∈ υ.P.shape := by rwa [hP]
      exact ⟨_, Finset.mem_filter.mpr ⟨(YoungDiagram.mem_cells _).mpr hu, rfl,
        (bm_left hg h hu).mpr ⟨τ.P_nonDot_eq_c_of_B hg _ _ hp
          (fun hd ↦ hn ((τ.dot_match _ _).mp ⟨hp, hd⟩).2), fun hh ↦ ht ⟨hh.1, hh.2.1⟩⟩⟩⟩
  rw [k.label, nextType, dif_pos hc, descentType_M]
  simp only [hb, boundary, correctB, tailExtraB]
  by_cases hz : τ.P.shape.colLen 0 = 0
  · rcases hg with he | he <;> simp [hz, he] <;> decide
  · have hnc := τ.Q_col0_no_c_of_B hg (i := τ.P.shape.colLen 0 - 1)
      (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))
    have hpos := Nat.pos_of_ne_zero hz
    rcases hg with he | he <;> cases hx : τ.Q.paint (τ.P.shape.colLen 0 - 1) 0 <;>
      simp [hz, hpos, he, hx] at hnc ⊢ <;> decide

private theorem firstColumns_B {τ υ ρ : PBP} (hg : IsB τ.γ)
    (h : τ.IsDescent υ) (k : υ.IsDescent ρ) (hl : τ.P.shape.colLen 0 ≤ τ.Q.shape.colLen 0) :
    (∑ i ∈ Finset.range (τ.P.shape.colLen 0), (τ.P.paint i 0).tailContrib) +
    (∑ i ∈ Finset.range (τ.Q.shape.colLen 0), (τ.Q.paint i 0).tailContrib) + tag τ.γ =
    (2 * (τ.P.shape.colLen 0 : ℤ) - 1, 2 * (τ.P.shape.colLen 0 : ℤ) - 1) +
      τ.paperTailSignature + tag ρ.γ := by
  have hp : (∑ i ∈ Finset.range (τ.P.shape.colLen 0), (τ.P.paint i 0).tailContrib) =
      ((τ.P.shape.colLen 0 : ℤ), (τ.P.shape.colLen 0 : ℤ)) := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ DRCSymbol.dot.tailContrib) ?_]
    · ext <;> simp [DRCSymbol.tailContrib]
    intro i hi
    by_cases hd : τ.P.paint i 0 = .dot
    · rw [hd]
    rw [τ.P_nonDot_eq_c_of_B hg _ _
      (YoungDiagram.mem_iff_lt_colLen.mpr (Finset.mem_range.mp hi)) hd]
    rfl
  have hq : (∑ i ∈ Finset.range (τ.P.shape.colLen 0), (τ.Q.paint i 0).tailContrib) =
      ((τ.P.shape.colLen 0 : ℤ) - 1, (τ.P.shape.colLen 0 : ℤ) - 1) + τ.boundary.tailContrib := by
    rw [boundary]
    cases he : τ.P.shape.colLen 0 with
    | zero => simp; decide
    | succ n =>
      rw [Finset.sum_range_succ, Finset.sum_congr rfl (g := fun _ ↦ DRCSymbol.dot.tailContrib) ?_]
      · simp [DRCSymbol.tailContrib]
      intro i hi
      have hn := Finset.mem_range.mp hi
      have hd := upper_dot_B hg (i := i) (by omega)
      rw [((τ.dot_match i 0).mp ⟨YoungDiagram.mem_iff_lt_colLen.mpr (by omega), hd⟩).2]
  have hsplit := Finset.sum_range_add (fun i ↦ (τ.Q.paint i 0).tailContrib)
    (τ.P.shape.colLen 0) (τ.Q.shape.colLen 0 - τ.P.shape.colLen 0)
  rw [Nat.add_sub_of_le hl, hq] at hsplit
  have he := tag_boundary hg h k hl
  rw [hp, hsplit, Finset.sum_eq_fold, paperTailSignature_B τ hg]
  have hf := congrArg Prod.fst he
  have hs := congrArg Prod.snd he
  simp only [Prod.fst_add, Prod.snd_add] at hf hs
  rw [show (0 : ℤ × ℤ) = (0, 0) from rfl]
  ext <;> simp only [tailSignature_B, Prod.fst_add, Prod.snd_add] <;> omega

/-- B signature formula for two checked descents. The diagonal term is one less
than twice the height of the first left column, accounting for the extra cell. -/
theorem twoStep_signature_B {τ υ ρ : PBP} (hg : τ.γ = .Bplus ∨ τ.γ = .Bminus)
    (h : τ.IsDescent υ) (k : υ.IsDescent ρ) (hl : τ.P.shape.colLen 0 ≤ τ.Q.shape.colLen 0) :
    ((τ.signature.1 : ℤ), (τ.signature.2 : ℤ)) =
      (2 * (τ.P.shape.colLen 0 : ℤ) - 1, 2 * (τ.P.shape.colLen 0 : ℤ) - 1) +
      ((ρ.signature.1 : ℤ), (ρ.signature.2 : ℤ)) + τ.paperTailSignature := by
  obtain ⟨_, hb, _, _, hp, hq⟩ := twoShapesB hg h k
  obtain ⟨hleft, hright⟩ := twoStep_paint_B hg h k
  have shift (D E : PaintedYoungDiagram) (hE : E.shape = D.shape.shiftLeft)
      (he : ∀ i j, (i,j) ∈ E.shape → E.paint i j = D.paint i (j+1)) :
      (∑ z ∈ D.shape.shiftLeft.cells, (D.paint z.1 (z.2 + 1)).tailContrib) = cellSum E := by
    rw [← hE, cellSum]
    apply Finset.sum_congr rfl
    rintro ⟨i, j⟩ hij
    rw [he i j ((YoungDiagram.mem_cells _).mp hij)]
  rw [← cellSum_orthogonal τ (.inl hg), ← cellSum_orthogonal ρ (.inl hb), cellSum_split τ.P,
    cellSum_split τ.Q, shift τ.P ρ.P hp hleft, shift τ.Q ρ.Q hq hright, add_add_add_comm,
    add_right_comm, firstColumns_B hg h k hl]
  abel

private theorem odd_B {τ : PBP} (hg : IsB τ.γ) :
    ((τ.signature.1 : ℤ) + τ.signature.2) % 2 = 1 := by
  rcases hg with he | he <;> simp [signature, he] <;> omega

theorem twoStep_twist_B {τ υ ρ : PBP} (hg : τ.γ = .Bplus ∨ τ.γ = .Bminus)
    (h : τ.IsDescent υ) (k : υ.IsDescent ρ) (hl : τ.P.shape.colLen 0 ≤ τ.Q.shape.colLen 0)
    (E : ILS) :
    ILS.charTwistCM (ILS.charTwistCM E (((ρ.signature.1 : ℤ) - ρ.signature.2 + 1) / 2))
      (((τ.signature.1 : ℤ) - τ.signature.2 + 1) / 2) = ILS.charTwistCM E τ.paperGammaTau := by
  have hs := twoStep_signature_B hg h k hl
  have hp := congrArg Prod.fst hs
  have hq := congrArg Prod.snd hs
  simp only [Prod.fst_add, Prod.snd_add] at hp hq
  exact τ.paperGammaTau_B_two_step E _ _ _ _ (odd_B (twoShapesB hg h k).2.1) (by omega)

end PBP

namespace DualPart

theorem computeAll_twoStep_B {dp : DualPart} {γ : RootType} {τ υ ρ : PBP} {wp : PPSet}
    {out : Option ACResult} (hm : (τ, wp, out) ∈ computeAll dp γ)
    (hg : γ = .Bplus ∨ γ = .Bminus) (h : τ.IsDescent υ) (k : υ.IsDescent ρ) :
    let z : ℤ := 2 * ((row dp 2 / 2 : ℕ) : ℤ) - 1
    ((τ.signature.1 : ℤ), (τ.signature.2 : ℤ)) =
      (z, z) + ((ρ.signature.1 : ℤ), (ρ.signature.2 : ℤ)) + τ.paperTailSignature := by
  obtain ⟨_, ht, hp, hq⟩ := (mem_extended _ _ _ _).mp ((mem_computeAll _ _ _ _ _).mp hm).1
  have hh : τ.P.shape.colLen 0 ≤ τ.Q.shape.colLen 0 := by
    rw [hp, hq, (special_first_B dp hg).1, (special_first_B dp hg).2]
    exact Nat.div_le_div_right (second_le_first dp)
  have hs := PBP.twoStep_signature_B (ht ▸ hg) h k hh
  rw [hp, (special_first_B dp hg).1] at hs
  exact hs

end DualPart

/-! ## The one-column D family of (11.4) -/

namespace DualPart

/-- The dual rows of (11.4), with k = m + 1. -/
def tailRows (m : ℕ) : DualPart := [2 * m + 1, 1]

abbrev ColumnD (m : ℕ) :=
  PBPSet .D (shapes (tailRows m) .D ∅).1 (shapes (tailRows m) .D ∅).2

private theorem tailRows_sorted (m : ℕ) : (tailRows m).SortedGE := by
  apply List.Pairwise.sortedGE
  simp [tailRows]

private theorem tailRows_odd (m : ℕ) : ∀ r ∈ tailRows m, Odd r := by
  simp [tailRows, Nat.odd_iff]

private theorem tailRows_pos (m : ℕ) : ∀ r ∈ tailRows m, 0 < r := by simp [tailRows]

theorem primitivePairs_tailRows (m : ℕ) : primitivePairs (tailRows m) .D = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro k hk
  have hp := (mem_primitivePairs _ _ _).mp hk
  rw [primitivePairs, Finset.mem_filter, Finset.mem_range,
    regular_eq (tailRows_sorted m) (tailRows_pos m)] at hk
  simp [tailRows] at hk
  have h := hk.1
  interval_cases k <;>
    simp [row, RootType.pairStart, List.getD, tailRows, regular,
      List.mergeSort_eq_insertionSort] at hp

theorem columnD_iff (m : ℕ) (τ : PBP) (wp : PPSet) :
    (τ, wp) ∈ extended (tailRows m) .D ↔
      (τ.γ = .D ∧ τ.P.shape = (shapes (tailRows m) .D ∅).1 ∧
        τ.Q.shape = (shapes (tailRows m) .D ∅).2) ∧ wp = ∅ := by
  rw [mem_extended, ← mem_selections, selections, Finset.mem_powerset, primitivePairs_tailRows,
    Finset.subset_empty, and_comm]

private theorem columnD_cols (m : ℕ) :
    (shapes (tailRows m) .D ∅).1.colLens = [m + 1] ∧
    (shapes (tailRows m) .D ∅).2.colLens = [] := by
  apply Prod.mk.inj
  have hg : GoodParity (tailRows m) .D :=
    fun r hr _ ↦ Nat.odd_iff.mp (tailRows_odd m r hr)
  rw [shapes_colLens, columnLists_empty _ _ (tailRows_sorted m) (tailRows_pos m) hg]
  simp [specialColumns, tailRows, dpartColLensP_D, dpartColLensQ_D]
  omega

private theorem columnD_shapes {m : ℕ} (t : ColumnD m) :
    t.val.P.shape.shiftLeft = ⊥ ∧ t.val.Q.shape = ⊥ ∧
      t.val.P.shape.colLen 0 = m + 1 := by
  obtain ⟨hP, hQ⟩ := columnD_cols m
  rw [← t.prop.2.1] at hP
  rw [← t.prop.2.2] at hQ
  have hp : t.val.P.shape.rowLen 0 = 1 := by rw [← YoungDiagram.length_colLens, hP]; rfl
  have hq : t.val.Q.shape.rowLen 0 = 0 := by rw [← YoungDiagram.length_colLens, hQ]; rfl
  refine ⟨le_bot_iff.mp ?_, le_bot_iff.mp ?_, ?_⟩
  · rintro ⟨i, j⟩ hij
    have hj := YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_shiftLeft.mp hij)
    have := t.val.P.shape.rowLen_anti 0 i (Nat.zero_le _)
    omega
  · rintro ⟨i,j⟩ hij
    have hj := YoungDiagram.mem_iff_lt_rowLen.mp hij
    have := t.val.Q.shape.rowLen_anti 0 i (Nat.zero_le _)
    omega
  · rw [← YoungDiagram.getElem_colLens (show 0 < t.val.P.shape.colLens.length by simp [hP])]
    simp [hP]

private theorem columnD_size {m : ℕ} (t : ColumnD m) :
    t.val.signature.1 + t.val.signature.2 = 2 * (m + 1) := by
  obtain ⟨hp, hq, hn⟩ := columnD_shapes t
  have hs := t.val.signature_sum_D t.prop.1
  have he : t.val.P.shape.col 0 = t.val.P.shape.cells := by
    apply Finset.filter_eq_self.mpr
    rintro ⟨i, _ | j⟩ hij
    · rfl
    · have := YoungDiagram.mem_shiftLeft.mpr ((YoungDiagram.mem_cells _).mp hij)
      rw [hp] at this
      exact (YoungDiagram.notMem_bot _ this).elim
  rw [YoungDiagram.colLen_eq_card, he] at hn
  simp [PBP.cardCells, hn, hq] at hs
  omega

private def emptyC : PBP :=
  PBP.ofLegal .C (.onShape ⊥ fun _ _ ↦ .dot) (.onShape ⊥ fun _ _ ↦ .dot) (by decide +kernel)

/-- Every single-column input computes the signed first entry from Lemma 11.1(a). -/
theorem computeAll_columnD {m : ℕ} (t : ColumnD m) :
    (t.val, ∅, some [(1, [((t.val.signature.1 : ℤ),
      if t.val.epsilon = 1 then -(t.val.signature.2 : ℤ) else (t.val.signature.2 : ℤ))])]) ∈
      computeAll (tailRows m) .D := by
  obtain ⟨hp, hq, hn⟩ := columnD_shapes t
  have hg := t.prop.1
  have h : t.val.IsDescent emptyC := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [PBP.nextType, hg, PBP.descentType]; rfl
    · simp [PBP.nextShapeP, hg, PBP.descentSide, hp]; rfl
    · simp [PBP.nextShapeQ, hg, PBP.descentSide, hq]; rfl
    · exact fun _ _ hm ↦ (YoungDiagram.notMem_bot _ hm).elim
    · exact fun _ _ hm ↦ (YoungDiagram.notMem_bot _ hm).elim
  have hd : t.val.depth ≠ 0 := by
    intro hz
    rw [(t.val.depth_zero.mp hz).1] at hn
    have : (0, 0) ∈ (⊥ : YoungDiagram) := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
    exact YoungDiagram.notMem_bot _ this
  refine (mem_computeAll _ _ _ _ _).mpr ⟨(columnD_iff _ _ _).mpr ⟨t.prop, rfl⟩, ?_⟩
  rw [PBP.computeAC_step h hd, PBP.computeAC_empty _ _ ⟨rfl, rfl⟩, Option.map_some, hg]
  exact congrArg some (lemma_11_1_a_r1_one .D (Or.inr (Or.inr rfl)) _ _
    (by omega) (by omega) _ _)

private theorem axis_epsilon {τ : PBP} (hg : τ.γ = .D)
    (hz : τ.signature.1 = 0 ∨ τ.signature.2 = 0) : τ.epsilon = 1 := by
  have hn : τ.P.countSym .d = 0 ∧ τ.Q.countSym .d = 0 := by
    simp [PBP.signature, hg] at hz
    omega
  have no (D : PaintedYoungDiagram) (h : D.countSym .d = 0) : D.hasDInCol0 = false := by
    simp only [PaintedYoungDiagram.countSym, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h
    simp only [PaintedYoungDiagram.hasDInCol0, decide_eq_false_iff_not, Finset.Nonempty]
    rintro ⟨x, hx⟩
    exact h (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2.2
  simp [PBP.epsilon, no _ hn.1, no _ hn.2]

private theorem columnD_inj {m : ℕ} (t u : ColumnD m)
    (hs : t.val.signature = u.val.signature) (he : t.val.epsilon = u.val.epsilon) : t = u := by
  have hp := t.prop.2.1.trans u.prop.2.1.symm
  have hq := t.prop.2.2.trans u.prop.2.2.symm
  have hd (v : ColumnD m) (i j : ℕ) : v.val.descentPaintL_DC i j = .dot := by
    rw [PBP.descentPaintL_DC]
    split
    · rfl
    apply v.val.P.paint_outside
    rw [← YoungDiagram.mem_shiftLeft, (columnD_shapes v).1]
    exact YoungDiagram.notMem_bot _
  have ⟨h₁, h₂⟩ := PBP.descent_inj_D t.val u.val t.prop.1 u.prop.1 hp hq
    (fun i j ↦ (hd t i j).trans (hd u i j).symm) hs he
  exact Subtype.ext (PBP.ext'' (t.prop.1.trans u.prop.1.symm)
    (PaintedYoungDiagram.ext' hp (funext fun i ↦ funext (h₁ i)))
    (PaintedYoungDiagram.ext' hq (funext fun i ↦ funext (h₂ i))))

/-- The signed first entry of the actual computation, using the independent sign bit. -/
def signedColumnD (m : ℕ) (u : ColumnD m × Fin 2) : SignTargetSet (2 * (m + 1)) :=
  ⟨lemma_11_1_signed_first_entry u.1.val.signature.1 u.1.val.signature.2 u.1.val.epsilon u.2,
    lemma_11_1_signed_first_entry_mem_SignTargetSet _ _ _ _ _ (by
      simpa using columnD_size u.1)⟩

private theorem signed_bits {p q : ℕ} {a b c d : Fin 2} (hn : 0 < p + q)
    (ha : p = 0 ∨ q = 0 → a = 1) (hb : p = 0 ∨ q = 0 → b = 1)
    (h : lemma_11_1_signed_first_entry p q a c = lemma_11_1_signed_first_entry p q b d) :
    a = b ∧ c = d := by
  unfold lemma_11_1_signed_first_entry at h
  dsimp only at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega

theorem signedColumnD_injective (m : ℕ) : Function.Injective (signedColumnD m) := by
  rintro ⟨t, a⟩ ⟨u, b⟩ h
  have he : lemma_11_1_signed_first_entry t.val.signature.1 t.val.signature.2 t.val.epsilon a =
      lemma_11_1_signed_first_entry u.val.signature.1 u.val.signature.2 u.val.epsilon b :=
    congrArg Subtype.val h
  obtain ⟨hp, hq⟩ := lemma_11_1_signed_injective_pq _ _ _ _
    (by omega) (by omega) (by omega) (by omega) _ _ _ _ he
  have hs : t.val.signature = u.val.signature := Prod.ext (by omega) (by omega)
  rw [hs] at he
  have hn := columnD_size u
  have ⟨hε, hab⟩ := signed_bits (by omega)
    (fun hz ↦ axis_epsilon t.prop.1 (by rwa [hs])) (axis_epsilon u.prop.1) he
  exact Prod.ext (columnD_inj t u hs hε) hab

/-- Lemma 11.1(b) for every dual partition (2k−1,1), k = m+1. -/
theorem signedColumnD_bijective (m : ℕ) : Function.Bijective (signedColumnD m) := by
  apply lemma_11_1_b_bijection_concrete _ _ (signedColumnD_injective m)
  have hc : Fintype.card (ColumnD m) = tripleSum (countPBP_D (tailRows m)) := by
    have hs := length_computeAll_D _ (tailRows_sorted m) (tailRows_odd m)
    rw [length_computeAll, primitivePairs_tailRows, Finset.card_empty, pow_zero,
      mul_one, mul_one] at hs
    exact hs
  rw [Fintype.card_prod, hc, Fintype.card_fin]
  simp [tailRows, countPBP_D, tripleSum, tailCoeffs, nu]
  split <;> omega

end DualPart

namespace DualPart

/-- At the empty dual partition the two B inputs are indexed by their label.
The Boolean is true for the plus label. -/
def signedEmptyB (u : Bool × Fin 2) : SignTargetSet 1 :=
  if u.1 then
    ⟨lemma_11_1_signed_first_entry 1 0 1 u.2,
      lemma_11_1_signed_first_entry_mem_SignTargetSet 1 0 1 u.2 1 rfl⟩
  else
    ⟨lemma_11_1_signed_first_entry 0 1 1 u.2,
      lemma_11_1_signed_first_entry_mem_SignTargetSet 0 1 1 u.2 1 rfl⟩

theorem computeAll_empty_B (plus : Bool) :
    (computeAll [] (if plus then .Bplus else .Bminus)).map (fun t ↦ t.2) =
      [(∅, some [(1, [(signedEmptyB (plus, 0)).val])])] := by
  have h (γ : RootType) : selectionList [] γ = [∅] := by
    rw [selectionList, show primitivePairs [] γ = ∅ by
      simp [primitivePairs, regular], Finset.sort_empty]
    rfl
  cases plus <;>
    simp only [computeAll, extended, h, atSelection, shapes, regular,
      List.mergeSort_eq_insertionSort] <;> rfl

theorem signedEmptyB_bijective : Function.Bijective signedEmptyB := by
  apply lemma_11_1_b_bijection_concrete _ _
  · rintro ⟨p, a⟩ ⟨q, b⟩ he
    have h := congrArg Subtype.val he
    cases p <;> cases q <;> fin_cases a <;> fin_cases b <;>
      first | rfl | exact (absurd h (by decide +kernel))
  · simp

end DualPart
