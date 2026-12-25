import CombUnipotent.MYD.Crossing
import CombUnipotent.MYD.BalancedCollision

/-! # A minimal additional hypothesis for Lemma 11.10 -/

namespace DualPart
open BMSZ.Orbit BMSZ.Orbit.SYD
variable {dp : DualPart} {b p : Bool} {τ σ : PBP} {w v : PPSet}

/-- At a positive tie in positions 2,3 the next invocation of Lemma 11.9
needs the third row to exceed the fifth. -/
def TailGap (dp : DualPart) : Prop :=
  row dp 2 = row dp 3 → 0 < row dp 3 → row dp 5 < row dp 3

theorem Quasi.tailGap (hq : Quasi dp (bdLabel b)) : TailGap dp := by
  intro he hp
  have hh := hq 0
  rw [show (bdLabel b).pairStart 0 = 2 by cases b <;> rfl] at hh
  have hz := hh he
  omega

theorem TailGap.inner {x y : ℕ} (hg : TailGap (x :: y :: y :: dp))
    (h : OrbitInput (x :: y :: y :: dp) (bdLabel b)) :
    first (y :: dp).tail.tail < first (y :: dp) := by
  have hy := h.tail.head_pos
  unfold TailGap at hg
  have ha : row (x :: y :: y :: dp) 2 = y := by rw [row,h.regular]; rfl
  have hb : row (x :: y :: y :: dp) 3 = y := by rw [row,h.regular]; rfl
  have hc : row (x :: y :: y :: dp) 5 = first dp.tail := by
    rw [row,h.regular]; cases dp <;> rfl
  rw [ha,hb,hc] at hg
  exact hg rfl hy

theorem BDParam.cut_perm (t : BDParam dp b τ w) (s : BDParam dp b σ v)
    (h : OrbitInput dp (bdLabel b)) (p : Bool)
    (he : ((τ.cycle w).cut p).realize = ((σ.cycle v).cut p).realize) :
    ((τ.cycle w).cut p).Perm ((σ.cycle v).cut p) := by
  have hu : (τ.cycle w).UnitCoeffs := (τ.cycle_multiplicity w).1
  have hv : (σ.cycle v).UnitCoeffs := (σ.cycle_multiplicity v).1
  exact (ACResult.realize_eq_iff_perm (hu.cut _) (hv.cut _) ((t.width h).cut _)
    ((s.width h).cut _)).mp he

theorem BDParam.tail_le (t : BDParam dp b τ w) (s : BDParam dp b σ v)
    (h : OrbitInput dp (bdLabel b)) (hn : b = true ∨ dp ≠ []) (hg : TailGap dp)
    (he : τ.epsilon = σ.epsilon) (hp : ((τ.cycle w).cut p).Perm ((σ.cycle v).cut p))
    (ha : (τ.cycle w).cut p ≠ []) :
    τ.paperTailSignature.1 ≤ σ.paperTailSignature.1 := by
  by_cases ht : FirstTie dp
  · obtain ⟨x,y,dp,rfl⟩ := ht
    have u := τ.isDescent_descended
    have z := τ.descended.isDescent_descended
    have r := t.double h u z
    exact PBP.no_cross (t.split h u z).1
      (s.split h σ.isDescent_descended σ.descended.isDescent_descended).1 he (t.tail_sum s)
      (r.both (bd_rest h) (hg.inner h)) hp ha
  obtain ⟨r,hr,hv⟩ := ACResult.cut_ne.mp ha
  exact le_of_eq ((t.plain_mark h hn ht _ hr).symm.trans
    (s.plain_mark h hn ht _ (ACResult.cut_mem_transfer hp hr hv)))

private theorem cut_nil {L R : ACResult} (hp : L.Perm R) : L = [] ↔ R = [] := by
  rw [← List.length_eq_zero_iff,← List.length_eq_zero_iff,hp.length_eq]

theorem BDParam.tail_eq (t : BDParam dp b τ w) (s : BDParam dp b σ v)
    (h : OrbitInput dp (bdLabel b)) (hn : b = true ∨ dp ≠ []) (hg : TailGap dp)
    (he : τ.epsilon = σ.epsilon) (hp : ((τ.cycle w).cut p).Perm ((σ.cycle v).cut p))
    (ha : (τ.cycle w).cut p ≠ []) :
    τ.paperTailSignature = σ.paperTailSignature := by
  have hb := mt (cut_nil hp).mpr ha
  have hk := le_antisymm (t.tail_le s h hn hg he hp ha) (s.tail_le t h hn hg he.symm hp.symm hb)
  have := t.tail_sum s
  exact Prod.ext hk (by omega)

/-- Lemma 11.10 with just the condition needed when applying Lemma 11.9
to the twice-descended pair. Both truncations are compared in the group. -/
theorem lemma_11_10 (h : OrbitInput dp (bdLabel b)) (hn : b = true ∨ dp ≠ []) (hg : TailGap dp)
    (t : BDParam dp b τ w) (s : BDParam dp b σ v)
    (hc : ((τ.cycle w).truncPlus.realize = (σ.cycle v).truncPlus.realize ∧
      τ.epsilon = σ.epsilon) ∨
      ((τ.cycle w).truncMinus.realize = (σ.cycle v).truncMinus.realize ∧
      (τ.cycle w).truncMinus.realize ≠ 0)) :
    τ.paperTailSignature = σ.paperTailSignature := by
  have ht := t.input h hn
  have hs := s.input h hn
  rcases hc with ⟨hp,he⟩|⟨hm,ha⟩
  · have hr := t.cut_perm s h true hp
    by_cases hz : (τ.cycle w).truncPlus = []
    · have hp₁ := (PBP.paperTailSignature_fst_zero_iff ht.tail).mpr (ht.plus_zero.mp hz)
      have hp₂ := (PBP.paperTailSignature_fst_zero_iff hs.tail).mpr
        (hs.plus_zero.mp ((cut_nil hr).mp hz))
      have := t.tail_sum s
      exact Prod.ext (by omega) (by omega)
    exact t.tail_eq s h hn hg he hr hz
  · have hr := t.cut_perm s h false hm
    have hz : (τ.cycle w).truncMinus ≠ [] := fun hh ↦ ha (by rw [hh]; rfl)
    have he := (ht.minus_ne.mp hz).trans (hs.minus_ne.mp (mt (cut_nil hr).mpr hz)).symm
    exact t.tail_eq s h hn hg he hr hz

theorem equal_rows_no_gap : ¬TailGap [1,1,1,1,1,1] := by
  simp only [TailGap,row,regular,List.mergeSort_eq_insertionSort]
  decide +kernel

end DualPart
