import CombUnipotent.MYD.BDInverse

/-!
# The exceptional fibres of the printed type D descent

At the first excess row q the left diagram reads r,c. If there is a c
further down the first column, change these three symbols from r,c,c to
s,r,r. This preserves the signature and the first-column d and gives a
second preimage of the same endpoint descent.
-/

namespace PBP

/-- The three cells to change in a D painting. Rows and columns start at zero. -/
structure EndpointMove (τ : PBP) (q k : ℕ) : Prop where
  label : τ.γ = .D
  height : τ.Q.shape.colLen 0 = q
  second : τ.P.shape.colLen 1 = q + 1
  lt : q < k
  start : τ.P.paint q 0 = .r
  corner : τ.P.paint q 1 = .c
  inside : τ.P.paint k 0 = .c

variable {τ σ υ : PBP} {q k : ℕ}

/-- Every case suppressed by the interval test admits the three-cell move. -/
theorem endpointMove_exists (hg : τ.γ = .D) (he : τ.endpointD) (hc : .c ∈ τ.excessD) :
    ∃ k, EndpointMove τ (τ.Q.shape.colLen 0) k := by
  obtain ⟨k, hk, _, hp⟩ := excessD_mem.mp hc
  obtain ⟨hm, hr, hq, _⟩ := he
  rw [hm, Nat.add_sub_cancel] at hr hq
  refine ⟨k, hg, rfl, hm, hk.lt_of_ne ?_, hr, hq, hp⟩
  rintro rfl
  rw [hr] at hp
  contradiction

namespace EndpointMove
open Redistribute
variable (h : EndpointMove τ q k)

/-- Lower the first r to s and both c's to r. -/
def paint (_h : EndpointMove τ q k) (i j : ℕ) : DRCSymbol :=
  if i = q ∧ j = 0 then .s
  else if (i = q ∧ j = 1) ∨ (i = k ∧ j = 0) then .r
  else τ.P.paint i j

theorem dot (i j : ℕ) : h.paint i j = .dot ↔ τ.P.paint i j = .dot := by
  unfold paint
  split
  · next he => obtain ⟨rfl,rfl⟩ := he; simp [h.start]
  split
  · next he => rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [h.corner, h.inside]
  rfl

/-- The left diagram with the three altered colours. -/
def diagram : PaintedYoungDiagram where
  shape := τ.P.shape
  paint := h.paint
  paint_outside i j hn := (h.dot i j).mpr (τ.P.paint_outside i j hn)

theorem lower (i j : ℕ) : (h.paint i j).layerOrd ≤ (τ.P.paint i j).layerOrd := by
  unfold paint
  split
  · next he => obtain ⟨rfl,rfl⟩ := he; rw [h.start]; decide
  split
  · next he =>
    rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rw [h.corner]; decide
    · rw [h.inside]; decide
  exact le_rfl

theorem no_c {i j : ℕ} (hj : j ≤ 1) : h.paint i j ≠ .c := by
  intro hc
  unfold paint at hc
  split at hc
  · contradiction
  split at hc
  · contradiction
  next hn =>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
    · exact hn (.inr ⟨τ.col_c_P 0 i k hc h.inside,rfl⟩)
    · exact hn (.inl ⟨τ.col_c_P 1 i q hc h.corner,rfl⟩)

/-- All predecessors of either former c have new layer at most r. -/
theorem mono : h.diagram.layerMonotone := by
  intro i j u v hi hj hm
  change (h.paint i j).layerOrd ≤ (h.paint u v).layerOrd
  have hl := (h.lower i j).trans (τ.mono_P i j u v hi hj hm)
  by_cases hs : u = q ∧ v = 0
  · obtain ⟨rfl,rfl⟩ := hs
    have hz : j = 0 := by omega
    subst j
    rcases hi.eq_or_lt with rfl | hi
    · exact le_rfl
    have hd := τ.col0_dot_below_Q_D h.label (hi.trans_eq h.height.symm)
    rw [(h.dot i 0).mpr hd]
    exact Nat.zero_le _
  conv_rhs => rw [paint, ite_eq_right hs]
  split
  · next he =>
    have hc : τ.P.paint u v = .c := by
      rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact h.corner
      · exact h.inside
    have hn : h.paint i j ≠ .c := h.no_c (by rcases he with h'|h' <;> omega)
    rw [hc] at hl
    revert hl hn
    cases h.paint i j <;> decide
  exact hl

theorem new_s {j : ℕ} (hs : h.paint q j = .s) : j = 0 := by
  by_contra hj
  simp only [paint, hj, and_false, ↓reduceIte] at hs
  split at hs
  · contradiction
  have hm := τ.P.cell_of_ne_dot (by decide) hs
  have hl := τ.mono_P q 0 q j le_rfl (Nat.zero_le _) hm
  rw [h.start, hs] at hl
  exact (by decide : ¬ DRCSymbol.r.layerOrd ≤ DRCSymbol.s.layerOrd) hl

theorem row_s : NoRepeat h.diagram .s := by
  intro i j l hj hl
  by_cases hi : i = q
  · subst i
    exact (h.new_s hj).trans (h.new_s hl).symm
  have hold (v : ℕ) (hv : h.paint i v = .s) : τ.P.paint i v = .s := by
    simp only [paint, hi, false_and, false_or, ↓reduceIte] at hv
    split at hv
    · contradiction
    exact hv
  exact (τ.row_s i .L .L j l (hold j hj) (hold l hl)).2

theorem new_r {j : ℕ} (hr : h.paint q j = .r) : j = 1 := by
  by_contra hj
  have h0 : j ≠ 0 := by rintro rfl; simp [paint] at hr
  simp [paint, h0, hj] at hr
  exact h0 (τ.row_r q .L .L j 0 hr h.start).2

theorem row_r : NoRepeat h.diagram .r := by
  intro i j l hj hl
  rcases lt_trichotomy i q with hi | rfl | hi
  · have hk := hi.trans h.lt
    simp only [diagram, paint, hi.ne, hk.ne, false_and, false_or, ↓reduceIte] at hj hl
    exact (τ.row_r i .L .L j l hj hl).2
  · exact (h.new_r hj).trans (h.new_r hl).symm
  · have hz (v : ℕ) (hv : h.diagram.paint i v = .r) : v = 0 := by
      have hm : (i,v) ∈ τ.P.shape := h.diagram.cell_of_ne_dot (by decide) hv
      by_contra hn
      have := YoungDiagram.mem_iff_lt_colLen.mp hm
      have := τ.P.shape.colLen_anti 1 v (by omega)
      have := h.second
      omega
    exact (hz j hj).trans (hz l hl).symm

theorem keep_d (i j : ℕ) : h.paint i j = .d ↔ τ.P.paint i j = .d := by
  unfold paint
  split
  · next he => obtain ⟨rfl,rfl⟩ := he; simp [h.start]
  split
  · next he => rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [h.corner, h.inside]
  rfl

theorem old_c {i j : ℕ} (hc : h.paint i j = .c) : τ.P.paint i j = .c := by
  unfold paint at hc
  split_ifs at hc
  exact hc

/-- The companion D painting on exactly the same two shapes. -/
def companion : PBP where
  γ := .D
  P := h.diagram
  Q := τ.Q
  sym_P _ _ _ := trivial
  sym_Q := by rw [← h.label]; exact τ.sym_Q
  dot_match i j := (and_congr_right fun _ ↦ h.dot i j).trans (τ.dot_match i j)
  mono_P := h.mono
  mono_Q := τ.mono_Q
  row_s := row_left h.row_s fun i j he ↦ by
    have hm := τ.Q.cell_of_ne_dot (by decide) he
    rw [τ.Q_all_dot_of_D h.label i j hm] at he
    contradiction
  row_r := row_left h.row_r fun i j he ↦ by
    have hm := τ.Q.cell_of_ne_dot (by decide) he
    rw [τ.Q_all_dot_of_D h.label i j hm] at he
    contradiction
  col_c_P j i l hi hl := τ.col_c_P j i l (h.old_c hi) (h.old_c hl)
  col_c_Q := τ.col_c_Q
  col_d_P j i l hi hl := τ.col_d_P j i l ((h.keep_d i j).mp hi) ((h.keep_d l j).mp hl)
  col_d_Q := τ.col_d_Q

theorem start_s : h.companion.P.paint q 0 = .s := by simp [companion, diagram, paint]

theorem corner_r : h.companion.P.paint q 1 = .r := by simp [companion, diagram, paint]

theorem inside_r : h.companion.P.paint k 0 = .r := by
  simp [companion, diagram, paint, h.lt.ne']

/-- On each side of the change we add back the other triple of colours. -/
theorem counts (x : DRCSymbol) :
    h.companion.P.countSym x +
      ((if .r = x then 1 else 0) + ((if .c = x then 1 else 0) + (if .c = x then 1 else 0))) =
    τ.P.countSym x +
      ((if .s = x then 1 else 0) + ((if .r = x then 1 else 0) + (if .r = x then 1 else 0))) := by
  let A : Finset (ℕ × ℕ) := {(q,0), (q,1), (k,0)}
  have ha : A ⊆ τ.P.shape.cells := by
    intro z hz
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact τ.P.cell_of_ne_dot (by decide) h.start
    · exact τ.P.cell_of_ne_dot (by decide) h.corner
    · exact τ.P.cell_of_ne_dot (by decide) h.inside
  let f (P : PaintedYoungDiagram) (z : ℕ × ℕ) := if P.paint z.1 z.2 = x then 1 else (0 : ℕ)
  have split (P : PaintedYoungDiagram) (hp : P.shape = τ.P.shape) :
      P.countSym x = (∑ z ∈ τ.P.shape.cells \ A, f P z) + ∑ z ∈ A, f P z := by
    rw [Finset.sum_sdiff ha]
    simp [f, PaintedYoungDiagram.countSym, hp]
  have rest : (∑ z ∈ τ.P.shape.cells \ A, f h.companion.P z) =
      ∑ z ∈ τ.P.shape.cells \ A, f τ.P z := by
    refine Finset.sum_congr rfl ?_
    rintro ⟨i,j⟩ hz
    have hn := (Finset.mem_sdiff.mp hz).2
    simp only [A, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or] at hn
    simp only [f, companion, diagram, paint, ite_eq_right hn.1,
      ite_eq_right (not_or.mpr hn.2)]
  rw [split h.companion.P rfl, split τ.P rfl, rest]
  simp [A, h.lt.ne]
  simp only [f, h.start_s, h.corner_r, h.inside_r, h.start, h.corner, h.inside]
  omega

/-- The two triples each contribute (4,2) to the signature. -/
theorem signature_eq : h.companion.signature = τ.signature := by
  have hc := h.counts .c
  have hd := h.counts .d
  have hs := h.counts .s
  have hr := h.counts .r
  have ho := h.counts .dot
  simp only [reduceCtorEq, ↓reduceIte] at hc hd hs hr ho
  simp only [signature, h.label, show h.companion.γ = .D from rfl,
    show h.companion.Q = τ.Q from rfl, Prod.mk.injEq]
  constructor <;> omega

theorem epsilon_eq : h.companion.epsilon = τ.epsilon := by
  have hd : h.companion.P.hasDInCol0 = τ.P.hasDInCol0 := by
    simp [PaintedYoungDiagram.hasDInCol0, companion, diagram, h.keep_d]
  rw [epsilon, epsilon, hd]
  rfl

theorem not_endpoint : ¬h.companion.endpointD := by
  intro he
  have hr : h.companion.P.paint (τ.P.shape.colLen 1 - 1) 0 = .r := he.2.1
  rw [h.second, Nat.add_sub_cancel, h.start_s] at hr
  contradiction

/-- The surviving columns have exactly the same dots and s's. -/
theorem low_iff (i j : ℕ) :
    i < dotScolLen h.companion.P (j+1) ↔ i < dotScolLen τ.P (j+1) := by
  rw [low h.companion.mono_P, low τ.mono_P]
  change ((i,j+1) ∈ τ.P.shape ∧ (h.paint i (j+1)).layerOrd ≤ 1) ↔ _
  by_cases hx : i = q ∧ j = 0
  · obtain ⟨rfl,rfl⟩ := hx
    simp [paint, h.corner, DRCSymbol.layerOrd]
  simp [paint, hx]

include h in
theorem corner_high : ¬q < dotScolLen τ.P 1 := by
  intro hi
  have hh := ((low τ.mono_P).mp hi).2
  rw [h.corner] at hh
  exact (by decide : ¬DRCSymbol.c.layerOrd ≤ 1) hh

theorem left (he : τ.endpointD) (i j : ℕ) :
    (if τ.endpointD ∧ i = τ.P.shape.colLen 1 - 1 ∧ j = 0 then .r
      else τ.descentPaintL_DC i j) = h.companion.nextPaintP i j := by
  have hn : ¬h.companion.correctD := fun hc ↦ h.not_endpoint
    ((correctD_iff _).mp hc).1
  simp only [nextPaintP, show h.companion.γ = .D from rfl, hn, false_and, ↓reduceIte,
    he, true_and, h.second, Nat.add_sub_cancel, descentPaintL_DC, h.low_iff]
  by_cases hx : i = q ∧ j = 0
  · obtain ⟨rfl,rfl⟩ := hx
    simp [h.corner_high, h.corner_r]
  simp [hx, companion, diagram, paint]

theorem right (i j : ℕ) : τ.descentPaintR_DC i j = h.companion.nextPaintQ i j := by
  simp only [nextPaintQ, show h.companion.γ = .D from rfl, descentPaintR_DC, h.low_iff]
  rfl

end EndpointMove

private theorem endpoint_criterion (hg : τ.γ = .D) (hs : σ.γ = .D)
    (hp : τ.P.shape = σ.P.shape) (hq : τ.Q.shape = σ.Q.shape)
    (hl : ∀ i j, (if τ.endpointD ∧ i = τ.P.shape.colLen 1 - 1 ∧ j = 0 then .r
      else τ.descentPaintL_DC i j) = σ.nextPaintP i j)
    (hr : ∀ i j, τ.descentPaintR_DC i j = σ.nextPaintQ i j) :
    τ.EndpointDescent υ ↔ σ.IsDescent υ := by
  have ht : σ.nextType = .C := by simp [nextType, hs, descentType]
  have hP : σ.nextShapeP = τ.P.shape.shiftLeft := by simp [nextShapeP, hs, hp, descentSide]
  have hQ : σ.nextShapeQ = τ.Q.shape := by simp [nextShapeQ, hs, hq, descentSide]
  constructor
  · rintro ⟨_, h₁, h₂, h₃, h₄, h₅⟩
    exact ⟨h₁.trans ht.symm, h₂.trans hP.symm, h₃.trans hQ.symm,
      fun i j hm ↦ (h₄ (i,j) hm).trans (hl i j),
      fun i j hm ↦ (h₅ (i,j) hm).trans (hr i j)⟩
  · intro h
    exact ⟨hg, h.label.trans ht, h.shapeP.trans hP, h.shapeQ.trans hQ,
      fun z hm ↦ (h.paintP _ _ hm).trans (hl _ _).symm,
      fun z hm ↦ (h.paintQ _ _ hm).trans (hr _ _).symm⟩

/-- Off the excluded cases, the printed descent agrees with the corrected one. -/
theorem endpoint_agree (hg : τ.γ = .D) (hc : τ.endpointD → .c ∉ τ.excessD) :
    τ.EndpointDescent υ ↔ τ.IsDescent υ := by
  have he : τ.correctD ↔ τ.endpointD := τ.correctD_iff.trans (and_iff_left_of_imp hc)
  exact endpoint_criterion hg hg rfl rfl
    (fun i j ↦ by simp only [nextPaintP, hg, he]) (fun i j ↦ by simp only [nextPaintQ, hg])

namespace EndpointMove
variable (h : EndpointMove τ q k)

/-- The old rule on the original agrees with both rules on its companion. -/
theorem descent_iff (he : τ.endpointD) :
    τ.EndpointDescent υ ↔ h.companion.IsDescent υ :=
  endpoint_criterion h.label rfl rfl rfl (h.left he) h.right

theorem companion_iff : h.companion.EndpointDescent υ ↔ h.companion.IsDescent υ :=
  endpoint_agree rfl (fun he ↦ (h.not_endpoint he).elim)

/-- The two corrected images are distinguished by the bottom of the first surviving column. -/
theorem separated (he : τ.endpointD) : τ.descended ≠ h.companion.descended := by
  intro ha
  have hs := τ.isDescent_descended
  have hm : (q,0) ∈ τ.descended.P.shape := by
    rw [hs.shapeP, nextShapeP, h.label]
    exact YoungDiagram.mem_shiftLeft.mpr (τ.P.cell_of_ne_dot (by decide) h.corner)
  have hc : .c ∈ τ.excessD := excessD_mem.mpr ⟨k, h.height.le.trans h.lt.le,
    YoungDiagram.mem_iff_lt_colLen.mp (τ.P.cell_of_ne_dot (by decide) h.inside), h.inside⟩
  have hn : ¬τ.correctD := fun h' ↦ ((correctD_iff _).mp h').2 hc
  have hv : τ.EndpointDescent τ.descended :=
    (h.descent_iff he).mpr (ha.symm ▸ h.companion.isDescent_descended)
  have hp := hs.paintP q 0 hm
  have hr := hv.2.2.2.2.1 (q,0) hm
  simp [h.second, he] at hr
  simp [nextPaintP, h.label, hn, descentPaintL_DC, h.corner_high, h.corner, hr] at hp

end EndpointMove

/-- The bottom of the first column must be d in every excluded case. -/
theorem endpoint_epsilon_zero (he : τ.endpointD) (hc : .c ∈ τ.excessD) :
    τ.epsilon = 0 := by
  obtain ⟨k, _, hk, hp⟩ := excessD_mem.mp hc
  have hm : (τ.P.shape.colLen 0 - 1,0) ∈ τ.P.shape :=
    YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
  have hd : τ.P.paint (τ.P.shape.colLen 0 - 1) 0 = .d := by
    rcases he.2.2.2 with h | h
    · have hl := τ.mono_P k 0 (τ.P.shape.colLen 0 - 1) 0 (by omega) le_rfl hm
      rw [hp,h] at hl
      exact ((by decide : ¬DRCSymbol.c.layerOrd ≤ DRCSymbol.r.layerOrd) hl).elim
    · exact h
  have hP : τ.P.hasDInCol0 = true := by
    rw [PaintedYoungDiagram.hasDInCol0, decide_eq_true_eq]
    exact ⟨(_,0), Finset.mem_filter.mpr ⟨hm,rfl,hd⟩⟩
  simp [epsilon,hP]

/-- A second preimage on the same shapes, for every excluded D painting. -/
theorem endpointD_collision_of_excess (hg : τ.γ = .D) (he : τ.endpointD) (hc : .c ∈ τ.excessD) :
    ∃ σ : PBP, σ.γ = .D ∧ σ.P.shape = τ.P.shape ∧ σ.Q = τ.Q ∧ τ ≠ σ ∧
      σ.signature = τ.signature ∧ σ.epsilon = τ.epsilon ∧ ¬σ.endpointD ∧
      τ.EndpointDescent σ.descended ∧ σ.EndpointDescent σ.descended ∧
      τ.descended ≠ σ.descended := by
  obtain ⟨k,h⟩ := endpointMove_exists hg he hc
  exact ⟨h.companion,rfl,rfl,rfl,fun e ↦ h.separated he (congrArg PBP.descended e),
    h.signature_eq,h.epsilon_eq,h.not_endpoint,
    (h.descent_iff he).mpr h.companion.isDescent_descended,
    h.companion_iff.mpr h.companion.isDescent_descended,h.separated he⟩

/-- Even in the excluded cases the endpoint rule defines a legal, unique target. -/
theorem endpointDescent_existsUnique (hg : τ.γ = .D) : ∃! υ, τ.EndpointDescent υ := by
  by_cases hc : τ.endpointD → .c ∉ τ.excessD
  · simp only [endpoint_agree hg hc]
    exact ⟨_,τ.isDescent_descended,fun _ h ↦ h.unique τ.isDescent_descended⟩
  push Not at hc
  obtain ⟨k,h⟩ := endpointMove_exists hg hc.1 hc.2
  simp only [h.descent_iff hc.1]
  exact ⟨_,h.companion.isDescent_descended,fun _ h' ↦ h'.unique h.companion.isDescent_descended⟩

namespace EndpointDescent

/-- In the excluded branch the corrected target restores a single c in the
old target. The altered cell is determined by that target alone. -/
theorem restore (h : τ.EndpointDescent υ) (he : τ.endpointD) (hc : .c ∈ τ.excessD)
    (i j : ℕ) (hm : (i,j) ∈ υ.P.shape) :
    τ.nextPaintP i j =
      if i = υ.P.shape.colLen 0 - 1 ∧ j = 0 then .c else υ.P.paint i j := by
  have hn : ¬τ.correctD := fun h' ↦ ((correctD_iff _).mp h').2 hc
  rw [h.2.2.1, YoungDiagram.colLen_shiftLeft]
  simp only [nextPaintP, h.1, hn, false_and, ↓reduceIte]
  split
  · next h' =>
    obtain ⟨rfl,rfl⟩ := h'
    obtain ⟨k,ha⟩ := endpointMove_exists h.1 he hc
    simp [descentPaintL_DC, ha.second, ha.corner_high, ha.corner]
  · next h' => simpa [he,h'] using (h.2.2.2.2.1 (i,j) hm).symm

/-- A common old image and agreement on the excluded branch give
a common corrected image. -/
theorem recover (ht : τ.EndpointDescent υ) (hs : σ.EndpointDescent υ)
    (he : τ.endpointD ∧ .c ∈ τ.excessD ↔ σ.endpointD ∧ .c ∈ σ.excessD) :
    σ.IsDescent τ.descended := by
  by_cases h : τ.endpointD ∧ .c ∈ τ.excessD
  · have k := he.mp h
    have h' := τ.isDescent_descended
    have htP : τ.descended.P.shape = υ.P.shape := by
      simp [h'.shapeP, nextShapeP, ht.1, descentSide, ht.2.2.1]
    have htQ : τ.descended.Q.shape = υ.Q.shape := by
      simp [h'.shapeQ, nextShapeQ, ht.1, descentSide, ht.2.2.2.1]
    refine ⟨by simp [h'.label, nextType, ht.1, hs.1],
      by simp [htP, hs.2.2.1, nextShapeP, hs.1, descentSide],
      by simp [htQ, hs.2.2.2.1, nextShapeQ, hs.1, descentSide], ?_, ?_⟩
    · intro i j hm
      rw [h'.paintP i j hm]
      rw [htP] at hm
      rw [ht.restore h.1 h.2 i j hm, hs.restore k.1 k.2 i j hm]
    · intro i j hm
      rw [h'.paintQ i j hm]
      rw [htQ] at hm
      simp only [nextPaintQ, ht.1, hs.1]
      exact (ht.2.2.2.2.2 (i,j) hm).symm.trans (hs.2.2.2.2.2 (i,j) hm)
  · have ht' := (endpoint_agree ht.1 (fun he hc ↦ h ⟨he,hc⟩)).mp ht
    rw [τ.isDescent_descended.unique ht']
    exact (endpoint_agree hs.1 (fun he' hc ↦ h (he.mpr ⟨he',hc⟩))).mp hs

end EndpointDescent
end PBP

namespace DualPart
open PBP
variable {dp : DualPart} {w : PPSet} {τ σ υ : PBP} {z : ℕ × ℕ} {e : Fin 2}

/-- Fix the dual partition, primitive choice, signature and epsilon in type D. -/
def EndpointSource (dp : DualPart) (w : PPSet) (z : ℕ × ℕ) (e : Fin 2) (τ : PBP) : Prop :=
  (τ,w) ∈ extended dp .D ∧ τ.signature = z ∧ τ.epsilon = e

/-- With the printed target fixed, one bit specifies a unique preimage
whenever it exists. -/
theorem EndpointSource.unique (ht : EndpointSource dp w z e τ) (hs : EndpointSource dp w z e σ)
    (hτ : τ.EndpointDescent υ) (hσ : σ.EndpointDescent υ)
    (he : τ.endpointD ∧ .c ∈ τ.excessD ↔ σ.endpointD ∧ .c ∈ σ.excessD) : τ = σ :=
  prop_3_15_b (special_of_extended ht.1) (special_of_extended hs.1)
    (.inr hτ.1) (by rw [hτ.1,hσ.1]) τ.isDescent_descended (hτ.recover hσ he)
    (ht.2.1.trans hs.2.1.symm) (ht.2.2.trans hs.2.2.symm)

/-- The companion lies in the same source and has the same printed target. -/
theorem EndpointSource.other (ht : EndpointSource dp w z e τ) (hτ : τ.EndpointDescent υ)
    (he : τ.endpointD) (hc : .c ∈ τ.excessD) :
    ∃ σ, EndpointSource dp w z e σ ∧ σ.EndpointDescent υ ∧ ¬σ.endpointD ∧ τ ≠ σ := by
  have ht' := (mem_extended _ _ _ _).mp ht.1
  obtain ⟨σ,hg,hp,hq,hne,hs,heps,hn,hτ',hσ,_⟩ := endpointD_collision_of_excess hτ.1 he hc
  have hh : EndpointSource dp w z e σ := ⟨(mem_extended _ _ _ _).mpr
    ⟨ht'.1,hg,hp.trans ht'.2.2.1,(congrArg PaintedYoungDiagram.shape hq).trans ht'.2.2.2⟩,
    hs.trans ht.2.1,heps.trans ht.2.2⟩
  exact ⟨σ,hh,(endpointDescent_existsUnique hτ.1).unique hτ' hτ ▸ hσ,hn,hne⟩

/-- The endpoint rule is injective on a fixed source exactly when there are
no paintings on that source removed by the interval test. -/
theorem endpoint_injective_iff (dp : DualPart) (w : PPSet) (z : ℕ × ℕ) (e : Fin 2) :
    (∀ τ σ υ : PBP, EndpointSource dp w z e τ → EndpointSource dp w z e σ →
      τ.EndpointDescent υ → σ.EndpointDescent υ → τ = σ) ↔
    (∀ τ, EndpointSource dp w z e τ → τ.endpointD → .c ∉ τ.excessD) := by
  constructor
  · intro hin τ ht he hc
    obtain ⟨υ,hτ,_⟩ := endpointDescent_existsUnique ((mem_extended _ _ _ _).mp ht.1).2.1
    obtain ⟨σ,hs,hσ,_,hne⟩ := ht.other hτ he hc
    exact hne (hin _ _ _ ht hs hτ hσ)
  · intro h τ σ υ ht hs hτ hσ
    exact ht.unique hs hτ hσ (iff_of_false
      (fun hh ↦ h _ ht hh.1 hh.2) (fun hh ↦ h _ hs hh.1 hh.2))

/-- The fibre of the printed D descent with all other data held fixed. -/
abbrev EndpointFibre (dp : DualPart) (w : PPSet) (z : ℕ × ℕ) (e : Fin 2) (υ : PBP) :=
  {τ : PBP // EndpointSource dp w z e τ ∧ τ.EndpointDescent υ}

/-- A fibre embeds in two points by remembering whether a c was lost. -/
def endpointFibreEmbedding (dp : DualPart) (w : PPSet) (z : ℕ × ℕ) (e : Fin 2) (υ : PBP) :
    EndpointFibre dp w z e υ ↪ Bool := by
  let f (t : EndpointFibre dp w z e υ) := decide (t.val.endpointD ∧ .c ∈ t.val.excessD)
  have hf : Function.Injective f := by
    intro t s h
    apply Subtype.ext
    apply t.property.1.unique s.property.1 t.property.2 s.property.2
    simpa only [f, decide_eq_true_eq] using (show f t = true ↔ f s = true by rw [h])
  exact ⟨f,hf⟩

instance : Finite (EndpointFibre dp w z e υ) :=
  Finite.of_injective _ (endpointFibreEmbedding dp w z e υ).injective

theorem endpoint_fibre_le_two (dp : DualPart) (w : PPSet) (z : ℕ × ℕ) (e : Fin 2) (υ : PBP) :
    Nat.card (EndpointFibre dp w z e υ) ≤ 2 := by
  simpa only [Nat.card_eq_fintype_card, Fintype.card_bool] using
    Nat.card_le_card_of_injective _ (endpointFibreEmbedding dp w z e υ).injective

theorem endpoint_fibre_two_iff (dp : DualPart) (w : PPSet) (z : ℕ × ℕ) (e : Fin 2) (υ : PBP) :
    Nat.card (EndpointFibre dp w z e υ) = 2 ↔
      ∃ τ : EndpointFibre dp w z e υ, τ.val.endpointD ∧ .c ∈ τ.val.excessD := by
  rw [Nat.card_eq_two_iff]
  constructor
  · rintro ⟨t,s,hne,_⟩
    by_contra! h
    exact hne (Subtype.ext (t.property.1.unique s.property.1 t.property.2 s.property.2
      (iff_of_false (fun hh ↦ h t hh.1 hh.2) (fun hh ↦ h s hh.1 hh.2))))
  · rintro ⟨t,he,hc⟩
    obtain ⟨σ,hs,hσ,hn,hne⟩ := t.property.1.other t.property.2 he hc
    refine ⟨t,⟨σ,hs,hσ⟩,fun h ↦ hne (congrArg Subtype.val h),Set.eq_univ_iff_forall.mpr ?_⟩
    intro a
    by_cases ha : a.val.endpointD ∧ .c ∈ a.val.excessD
    · exact Set.mem_insert_iff.mpr (.inl (Subtype.ext
        (a.property.1.unique t.property.1 a.property.2 t.property.2 (iff_of_true ha ⟨he,hc⟩))))
    · exact Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr (Subtype.ext
        (a.property.1.unique hs a.property.2 hσ (iff_of_false ha (fun h ↦ hn h.1)))))

end DualPart
