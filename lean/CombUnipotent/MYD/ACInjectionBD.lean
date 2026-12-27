import CombUnipotent.MYD.ACInjectionMatch

/-! # Injectivity of the orthogonal cycle at separated distinguished pairs -/

namespace DualPart
open BMSZ.Orbit SignatureCounts ACResult
variable {dp : DualPart} {x y z : ℕ} {b : Bool} {τ σ : PBP} {w v : PPSet}

private theorem short_quasi (h : OrbitInput dp (bdLabel b)) (hl : dp.length ≤ 2) :
    Quasi dp (bdLabel b) := by
  intro i he
  have hp : 2 ≤ (bdLabel b).pairStart i := by cases b <;> simp [RootType.pairStart,bdLabel]
  rw [he,row,h.regular,List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega)]
  rfl

private theorem strict_cycle (h : OrbitInput (x :: y :: z :: dp) (bdLabel b))
    (t : BDParam (x :: y :: z :: dp) b τ w) (hy : y ≠ z) :
    τ.cycle w = τ.standardCycle (τ.descended.descended.cycle w.descendCM) w.epsilon
      (standardParameter (y :: z :: dp) (bdLabel b).dualDescent) := by
  have u := τ.isDescent_descended
  obtain ⟨hi,hu⟩ := descent_input (h.of_ordinary t.type.symm) t.mem u
  have ht := bd_tail h t.paint
  have hz : τ.descended.depth ≠ 0 := by
    rw [Ne,depth_iff hi hu,bd_mid_type t h u]
    intro he
    have := (bd_mid_zero h he).2.2
    contradiction
  have hh := lemma_11_5_a hi hu ht u τ.descended.isDescent_descended (bd_nonzero h t) hz hy
  rw [PPSet.descend_orthogonal t.orthogonal,PPSet.descend_symplectic (ht.middle u).1,
    bd_mid_type t h u] at hh
  exact hh

private theorem tie_bit (h : OrbitInput (x :: y :: y :: dp) (bdLabel b))
    (t : BDParam (x :: y :: y :: dp) b τ w) : w.epsilon = 0 := by
  have u := τ.isDescent_descended
  obtain ⟨hi,hu⟩ := descent_input (h.of_ordinary t.type.symm) t.mem u
  have he := cm_tie_primitive hi hu ((bd_tail h t.paint).middle u).1 rfl
  rwa [PPSet.descend_orthogonal t.orthogonal] at he

private theorem next_match (h : OrbitInput (x :: y :: z :: dp) (bdLabel b))
    (hg : PairGap (x :: y :: z :: dp) (bdLabel b))
    (t : BDParam (x :: y :: z :: dp) b τ w) (s : BDParam (x :: y :: z :: dp) b σ v)
    (hh : BDMatch τ w σ v) :
    w.epsilon = v.epsilon ∧ BDMatch τ.descended.descended w.descendCM
      σ.descended.descended v.descendCM := by
  have u := τ.isDescent_descended
  have u' := τ.descended.isDescent_descended
  have z' := σ.isDescent_descended
  have z'' := σ.descended.isDescent_descended
  have r := t.double h u u'
  have r' := s.double h z' z''
  have hi := bd_rest h
  have hg' := (hg.rest h).tailGap
  by_cases hy : y = z
  · subst z
    obtain ⟨p,hp,hn⟩ := PBP.recover_split hh.weights hh.sign hh.common
      (t.split h u u').1 (s.split h z' z'').1
    exact ⟨(tie_bit h t).trans (tie_bit h s).symm,
      r.match_of_inner_cut r' hi (by simp) hg' (hg.tailGap.inner h) hp hn⟩
  · have hc := hh.common
    rw [strict_cycle h t hy,strict_cycle h s hy] at hc
    have hp := PBP.recover_standard hh.weights hh.sign hc
    obtain ⟨he,hp⟩ := r.cancel r' hi (fun _ ↦ .inr (by simp)) (fun _ ↦ .inr (by simp)) hp
    exact ⟨he,r.match_of_perm r' hi hg' hp⟩

theorem BDMatch.recover {dp : DualPart} {τ σ : PBP} {w v : PPSet}
    (hh : BDMatch τ w σ v) (h : OrbitInput dp (bdLabel b)) (hg : PairGap dp (bdLabel b))
    (t : BDParam dp b τ w) (s : BDParam dp b σ v) : τ = σ ∧ w = v := by
  match dp with
  | [] | [_] | [_,_] => exact hh.quasi h (short_quasi h (by simp)) t s
  | x :: y :: z :: dp =>
    obtain ⟨he,hm⟩ := next_match h hg t s hh
    have u := τ.isDescent_descended
    have u' := τ.descended.isDescent_descended
    have z' := σ.isDescent_descended
    have z'' := σ.descended.isDescent_descended
    obtain ⟨hd,hw⟩ := BDMatch.recover hm (bd_rest h) (hg.rest h)
      (t.double h u u') (s.double h z' z'')
    exact ⟨prop_11_4_injective t.special s.special t.orthogonal (t.type.trans s.type.symm)
      u u' z' (by rw [hd]; exact z'') ((bd_tail h t.paint).perm (bd_tail h s.paint)
        hh.weights hh.sign),PPSet.recover he hw⟩
termination_by dp.length

/-- Both B labels and arbitrary primitive selections are allowed. -/
theorem bd_recover (h : OrbitInput dp (bdLabel b)) (hg : PairGap dp (bdLabel b))
    (t : BDParam dp b τ w) (s : BDParam dp b σ v)
    (hp : (τ.cycle w).Perm (σ.cycle v)) : τ = σ ∧ w = v :=
  (t.match_of_perm s h hg.tailGap hp).recover h hg t s

/-- Equality of integral cycles also recovers the determinant bit. -/
theorem bdCycle_injective (h : OrbitInput dp (bdLabel b)) (hn : b = true ∨ dp ≠ [])
    (hg : PairGap dp (bdLabel b)) : Function.Injective (bdCycle dp b) := by
  rintro ⟨⟨⟨τ,w⟩,t⟩,e⟩ ⟨⟨⟨σ,v⟩,s⟩,f⟩ he
  change BDParam dp b τ w at t
  change BDParam dp b σ v at s
  obtain ⟨hef,_,hp⟩ := prop_11_12 (t.input h hn) (s.input h hn) (t.type.trans s.type.symm) he
  have hh := (DualPart.realize_eq_iff_perm (h.of_ordinary t.type.symm) t.mem
    (h.of_ordinary s.type.symm) s.mem (bvCols_of_ordinary (t.type.trans s.type.symm) _)).mp hp
  obtain ⟨rfl,rfl⟩ := bd_recover h hg t s hh
  exact Prod.ext rfl hef

end DualPart
