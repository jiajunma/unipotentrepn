import CombUnipotent.MYD.Recolor
import CombUnipotent.MYD.Algorithm
import CombUnipotent.MYD.Multiplicity

/-!
# The corrected descent is total

The cells in Lemmas 3.10 and 3.12 admit the two changes of color.
Consequently the original checked algorithm succeeds on every PBP.
The resulting list may still be empty for arbitrary data.
-/

namespace PBP
open Redistribute

variable {τ : PBP}

theorem correctB_recolor (hg : τ.γ = .Bplus) (hc : τ.correctB) :
    Recolor τ.naive (τ.P.shape.colLen 0 - 1) .s := by
  let r := τ.P.shape.colLen 0 - 1
  obtain ⟨hm,hh⟩ := hc
  have hp : (r,0) ∈ τ.P.shape := YoungDiagram.mem_iff_lt_colLen.mpr (by unfold r; omega)
  have hn : τ.P.paint r 0 ≠ .dot := by
    intro he
    have hd := ((τ.dot_match _ _).mp ⟨hp,he⟩).2
    change τ.Q.paint (τ.P.shape.colLen 0 - 1) 0 = .dot at hd
    rcases hh with hh|hh <;> simp_all
  have ha := τ.P_nonDot_eq_c_of_B (Or.inl hg) _ _ hp hn
  have ht : descentSide τ.γ = .R := by rw [hg]; rfl
  have hs := τ.sourceR ht
  have hl : τ.naive.γ = .M := by simp [nextType,hg,descentType]
  refine ⟨?_,?_,Or.inl ⟨hl,rfl⟩,?_⟩
  · simp only [naive_P,nextShapeP,ht,reduceCtorEq,ite_false]
    omega
  · have h₁ : ¬ r < dotScolLen τ.Q (0+1) := fun h ↦ hn (hs.left_dot h).2
    have h₂ : ¬ r < dotScolLen τ.P 0 := fun h ↦ hn (hs.low_other.mp h).2
    change τ.naive.P.paint r 0 = .c
    rw [(τ.naive_B (Or.inl hg) _ _).1,descentPaintL_BM,ite_eq_right h₁,ite_eq_right h₂,ha]
  · rintro (_|_) j he
    · change τ.naive.P.paint r j = .s at he
      rw [naive_R _ ht] at he
      obtain ⟨_,hm',hd⟩ := hs.refill_s.mp he
      have hle := τ.mono_P r 0 r j le_rfl (Nat.zero_le _) hm'
      rw [ha,hd] at hle
      contradiction
    · exact no_s (by rw [hl]; decide) τ.naive.sym_Q _ _ he

theorem correctD_recolor (hg : τ.γ = .D) (hc : τ.correctD) :
    Recolor τ.naive (τ.P.shape.colLen 1 - 1) .r := by
  obtain ⟨hm,hr,ha,_⟩ := hc
  have hl : τ.naive.γ = .C := by simp [nextType,hg,descentType]
  let r := τ.P.shape.colLen 1 - 1
  refine ⟨?_,?_,Or.inr ⟨hl,rfl⟩,?_⟩
  · rw [naive_P,nextShapeP,hg]; simp [descentSide,YoungDiagram.colLen_shiftLeft]
    omega
  · rw [(τ.naive_D hg _ _).1,descentPaintL_DC]
    split
    · next he =>
      have hle := ((low τ.mono_P).mp he).2
      rw [ha] at hle
      contradiction
    · exact ha
  · rintro (_|_) j he
    · change τ.naive.P.paint r j = .r at he
      rw [naive_L _ (by rw [hg]; rfl)] at he
      have ht : τ.P.paint r (j+1) = .r := crop_high (by decide) he
      have := (τ.row_r r .L .L 0 (j+1) hr ht).2
      omega
    · change τ.naive.Q.paint r j = .r at he
      have hq := τ.naive.sym_Q _ _ (τ.naive.Q.cell_of_ne_dot (by decide) he)
      rw [hl,he] at hq
      exact (by decide : ¬ DRCSymbol.r.allowed .C .R) hq

theorem lemma_3_10 (hg : τ.γ = .Bplus) (hc : τ.correctB) :
    τ.IsDescent (correctB_recolor hg hc).result := by
  refine ⟨τ.naive_label,τ.naive_P,τ.naive_Q,?_,?_⟩
  · intro i j _
    change (if i = τ.P.shape.colLen 0 - 1 ∧ j = 0 then .s else τ.naive.P.paint i j) = _
    simp only [nextPaintP,hg,hc,true_and,(τ.naive_B (Or.inl hg) i j).1]
  · intro i j _
    rw [nextPaintQ,hg]
    exact (τ.naive_B (Or.inl hg) i j).2

theorem lemma_3_12 (hg : τ.γ = .D) (hc : τ.correctD) :
    τ.IsDescent (correctD_recolor hg hc).result := by
  refine ⟨τ.naive_label,τ.naive_P,τ.naive_Q,?_,?_⟩
  · intro i j _
    change (if i = τ.P.shape.colLen 1 - 1 ∧ j = 0 then .r else τ.naive.P.paint i j) = _
    simp only [nextPaintP,hg,hc,true_and,(τ.naive_D hg i j).1]
  · intro i j _
    rw [nextPaintQ,hg]
    exact (τ.naive_D hg i j).2

theorem naive_descent (hb : τ.γ = .Bplus → ¬τ.correctB) (hd : τ.γ = .D → ¬τ.correctD) :
    τ.IsDescent τ.naive := by
  refine ⟨τ.naive_label,τ.naive_P,τ.naive_Q,?_,?_⟩
  · intro i j _
    rw [nextPaintP]
    cases he : τ.γ with
    | Bplus => simpa only [hb he,false_and,ite_false] using (τ.naive_B (Or.inl he) i j).1
    | Bminus => exact (τ.naive_B (Or.inr he) i j).1
    | C => exact (τ.naive_C he i j).1
    | D => simpa only [hd he,false_and,ite_false] using (τ.naive_D he i j).1
    | M => exact (τ.naive_M he i j).1
  · intro i j _
    rw [nextPaintQ]
    cases he : τ.γ with
    | Bplus => exact (τ.naive_B (Or.inl he) i j).2
    | Bminus => exact (τ.naive_B (Or.inr he) i j).2
    | C => exact (τ.naive_C he i j).2
    | D => exact (τ.naive_D he i j).2
    | M => exact (τ.naive_M he i j).2

theorem exists_unique_descent (τ : PBP) : ∃! υ, τ.IsDescent υ := by
  suffices ∃ υ, τ.IsDescent υ by
    obtain ⟨υ,h⟩ := this
    exact ⟨υ,h,fun _ g ↦ g.unique h⟩
  by_cases hb : τ.γ = .Bplus ∧ τ.correctB
  · exact ⟨_,lemma_3_10 hb.1 hb.2⟩
  by_cases hd : τ.γ = .D ∧ τ.correctD
  · exact ⟨_,lemma_3_12 hd.1 hd.2⟩
  exact ⟨_,naive_descent (not_and.mp hb) (not_and.mp hd)⟩

theorem descend_success (τ : PBP) : τ.descend?.isSome := by
  obtain ⟨υ,h,_⟩ := τ.exists_unique_descent
  rw [(τ.descend?_eq_some υ).mpr h]; rfl

def descended (τ : PBP) := τ.descend?.get τ.descend_success

theorem isDescent_descended (τ : PBP) : τ.IsDescent τ.descended :=
  (τ.descend?_eq_some _).mp (Option.some_get _).symm

theorem computeAC_success (τ : PBP) (wp : PPSet) : ∃ ac, τ.computeAC wp = some ac := by
  induction hd : τ.depth generalizing τ wp with
  | zero => exact ⟨_,τ.computeAC_empty wp (τ.depth_zero.mp hd)⟩
  | succ n ih =>
    have hn : τ.depth ≠ 0 := by omega
    have h := τ.isDescent_descended
    have ht : τ.descended.depth = n := Nat.succ.inj ((h.depth hn).trans hd)
    obtain ⟨ac,he⟩ := ih τ.descended (wp.descend τ.γ) ht
    rw [computeAC_step h hn,he]
    exact ⟨_,rfl⟩

theorem descentChain_success (τ : PBP) :
    ∃ base ts, τ.descentChain? = some (base,ts) ∧ ts.length = τ.depth ∧
      ts.headD base = τ ∧ IsDescentChain base ts := by
  obtain ⟨ac,ha⟩ := τ.computeAC_success ∅
  obtain ⟨base,ts,hl,he,h,_⟩ := (τ.computeAC_spec _ _).mp ha
  exact ⟨base,ts,(τ.descentChain?_eq_some _ _).mpr ⟨hl,he,h⟩,hl,he,h⟩

/-- A total interface to the existing checked algorithm. -/
def cycle (τ : PBP) (wp : PPSet) : ACResult :=
  (τ.computeAC wp).get (by obtain ⟨a,ha⟩ := τ.computeAC_success wp; rw [ha]; rfl)

theorem computeAC_eq (τ : PBP) (wp : PPSet) : τ.computeAC wp = some (τ.cycle wp) :=
  (Option.some_get _).symm

theorem cycle_empty (τ : PBP) (wp : PPSet) (he : τ.depth = 0) :
    τ.cycle wp = AC.base τ.γ :=
  Option.some.inj ((τ.computeAC_eq wp).symm.trans (τ.computeAC_empty wp (τ.depth_zero.mp he)))

theorem IsDescent.cycle_step {υ : PBP} (hd : τ.IsDescent υ) (hn : τ.depth ≠ 0) (wp : PPSet) :
    τ.cycle wp = AC.step (υ.cycle (wp.descend τ.γ)) τ.γ τ.signature.1 τ.signature.2
      τ.epsilon (if τ.γ = .C ∨ τ.γ = .M then wp.epsilon else 0) := by
  apply Option.some.inj
  rw [← computeAC_eq,computeAC_step hd hn,υ.computeAC_eq]
  rfl

theorem cycle_valid_sign (τ : PBP) (wp : PPSet) :
    ∀ z ∈ τ.cycle wp, ILS.ValidFor z.2 τ.γ ∧
      ILS.sign z.2 = (↑τ.signature.1,↑τ.signature.2) :=
  computeAC_valid_sign (τ.computeAC_eq wp)

theorem cycle_multiplicity (τ : PBP) (wp : PPSet) : (τ.cycle wp).IsMultiplicityFree :=
  computeAC_isMultiplicityFree (τ.computeAC_eq wp)

end PBP

namespace DualPart

variable {dp : DualPart} {γ : RootType} {τ : PBP} {wp : PPSet}

theorem computeAll_success (h : (τ,wp) ∈ extended dp γ) :
    (τ,wp,some (τ.cycle wp)) ∈ computeAll dp γ :=
  (mem_computeAll _ _ _ _ _).mpr ⟨h,τ.computeAC_eq wp⟩

theorem computeAll_no_none (dp : DualPart) (γ : RootType) (τ : PBP) (wp : PPSet) :
    (τ,wp,none) ∉ computeAll dp γ := by
  simp [mem_computeAll,τ.computeAC_eq wp]

/-- The same output order and same coefficients, without Option. -/
def cycles (dp : DualPart) (γ : RootType) : List (PBP × PPSet × ACResult) :=
  (extended dp γ).map fun (τ,w) ↦ (τ,w,τ.cycle w)

theorem computeAll_cycles (dp : DualPart) (γ : RootType) :
    computeAll dp γ = (cycles dp γ).map fun (τ,w,ac) ↦ (τ,w,some ac) := by
  simp [computeAll,cycles,List.map_map,Function.comp_def,PBP.computeAC_eq]

end DualPart
