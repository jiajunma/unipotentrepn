import CombUnipotent.MYD.StandardDiagram

/-! # Recovering both the special painting and the selected primitive pairs -/

namespace DualPart
open BMSZ.Orbit BMSZ.Orbit.SYD SignatureCounts
variable {dp : DualPart} {x y : ℕ} {τ σ υ ν ρ : PBP} {w v : PPSet} {b : Bool} {e f : Fin 2}

theorem cycle_signature {γ : RootType} (h : OrbitInput dp γ) (t : (τ,w) ∈ extended dp γ)
    (he : (τ.cycle w).Perm (σ.cycle v)) : τ.signature = σ.signature := by
  obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil _ (cycle_nonzero h t).1
  have ha := (τ.cycle_valid_sign w r hr).2.symm.trans (σ.cycle_valid_sign v r (he.mem_iff.mp hr)).2
  simp only [Prod.mk.injEq,Int.natCast_inj] at ha
  exact Prod.ext ha.1 ha.2

theorem BDParam.last (t : BDParam dp b τ w) (s : BDParam dp b σ v)
    (h : OrbitInput dp (bdLabel b)) (hn : b = true ∨ dp ≠ [])
    (he : (τ.cycle w).Perm (σ.cycle v)) (hd : τ.descended = σ.descended)
    (hw : selections dp (bdLabel b) = {∅}) : τ = σ ∧ w = v := by
  have hs := cycle_signature (h.of_ordinary t.type.symm) t.mem he
  have hp := (t.input h hn).epsilon_eq (s.input h hn) he
  refine ⟨prop_3_15_b t.special s.special t.orthogonal (t.type.trans s.type.symm)
    τ.isDescent_descended (hd.symm ▸ σ.isDescent_descended) hs hp,?_⟩
  have ht := t.choice
  have hv := s.choice
  rw [hw,Finset.mem_singleton] at ht hv
  exact ht.trans hv.symm

theorem choices_one_B (h : OrbitInput dp (bdLabel true)) (hl : dp.length ≤ 1) :
    selections dp (bdLabel true) = {∅} := by
  cases dp with
  | nil => exact selections_empty _
  | cons x dp =>
    obtain rfl : dp = [] := by simpa using hl
    rw [selections_bd h (bd_orthogonal (b := true) rfl) (.inl rfl),selections_empty]

theorem BDParam.one_B (t : BDParam dp true τ w) (s : BDParam dp true σ v)
    (h : OrbitInput dp (bdLabel true)) (hl : dp.length ≤ 1)
    (he : (τ.cycle w).Perm (σ.cycle v)) : τ = σ ∧ w = v := by
  obtain ⟨_,_,hu,ha,_⟩ := b_one_data h hl t.paint
  obtain ⟨_,_,hv,hb,_⟩ := b_one_data h hl s.paint
  exact t.last s h (.inl rfl) he (PBP.empty_eq hu hv (ha.trans hb.symm)) (choices_one_B h hl)

theorem choices_last_D (h : OrbitInput [x,1] (bdLabel false)) :
    selections [x,1] (bdLabel false) = {∅} := by
  rw [selections_bd h (bd_orthogonal (b := false) rfl) (.inl rfl)]
  exact selections_tailed h.tail

theorem BDParam.last_D (t : BDParam [x,1] false τ w) (h : OrbitInput [x,1] (bdLabel false)) :
    τ.descended.depth = 0 ∧ τ.descended.γ = .C := by
  have u := τ.isDescent_descended
  obtain ⟨hi,hu⟩ := descent_input (h.of_ordinary t.type.symm) t.mem u
  have hm : τ.descended.γ = .C := bd_mid_type t h u
  exact ⟨(depth_iff hi hu).mpr (by rw [hm]; rfl),hm⟩

theorem BDParam.empty_D (t : BDParam [] false τ w) (h : OrbitInput [] (bdLabel false)) :
    τ = emptyD ∧ w = ∅ := by
  have ha := empty_depth (h.of_ordinary t.type.symm) t.mem
  have hb := ((bd_cases t.type).resolve_left (by simp)).2
  exact ⟨PBP.empty_eq ha (emptyD.depth_zero.mpr ⟨rfl,rfl⟩) hb,
    by simpa [selections_empty] using t.choice⟩

theorem BDParam.bit (t : BDParam (x :: y :: dp) b τ w)
    (h : OrbitInput (x :: y :: dp) (bdLabel b)) (hq : Quasi (x :: y :: dp) (bdLabel b)) :
    w.epsilon = 1 → b = true ∨ dp ≠ [] :=
  ((bd_choice_iff (w := w.descendCM) (e := w.epsilon) h hq).mp
    (by rw [PPSet.prepend_descend]; exact t.choice)).2

theorem BDParam.cancel (t : BDParam dp b τ w) (s : BDParam dp b σ v)
    (h : OrbitInput dp (bdLabel b)) (he : e = 1 → b = true ∨ dp ≠ [])
    (hf : f = 1 → b = true ∨ dp ≠ [])
    (hp : ((τ.cycle w).pre e).Perm ((σ.cycle v).pre f)) :
    e = f ∧ (τ.cycle w).Perm (σ.cycle v) := by
  by_cases hn : b = true ∨ dp ≠ []
  · obtain ⟨a,_,b⟩ := det_cancel (t.input h hn) (s.input h hn) hp
    exact ⟨a,b⟩
  have ha : e ≠ 1 := mt he hn
  have hb : f ≠ 1 := mt hf hn
  rw [show e = 0 by omega,show f = 0 by omega,ACResult.pre_zero,ACResult.pre_zero] at hp
  exact ⟨by omega,hp⟩

theorem stitch_recover {F G : ILS} {n : ℕ}
    (he : τ.epsilon = σ.epsilon) (hp : τ.stitch n F = σ.stitch n G) :
    τ.paperTailSignature = σ.paperTailSignature ∧ F = G := by
  have hs := congrArg mark hp
  rw [PBP.stitch,PBP.stitch,ILS.mark_post,ILS.mark_post,he] at hs
  have hh : τ.paperTailSignature = σ.paperTailSignature := by
    change (τ.paperTailSignature.1,if σ.epsilon = 1 then -τ.paperTailSignature.2 else τ.paperTailSignature.2) =
      (σ.paperTailSignature.1,if σ.epsilon = 1 then -σ.paperTailSignature.2 else σ.paperTailSignature.2) at hs
    rw [Prod.ext_iff]
    split_ifs at hs <;> simpa only [Prod.mk.injEq,neg_inj] using hs
  exact ⟨hh,PBP.stitch_cancel hh he hp⟩

/-- Lemma 11.13, with equality of both labels even when the input has type B. -/
theorem lemma_11_13 {dp : DualPart} {τ σ : PBP} {w v : PPSet}
    (h : OrbitInput dp (bdLabel b)) (hq : Quasi dp (bdLabel b))
    (t : BDParam dp b τ w) (s : BDParam dp b σ v)
    (he : (τ.cycle w).Perm (σ.cycle v)) : τ = σ ∧ w = v := by
  match dp with
  | [] =>
    cases b with
    | true => exact t.one_B s h (by simp) he
    | false =>
      obtain ⟨rfl,rfl⟩ := t.empty_D h
      obtain ⟨rfl,rfl⟩ := s.empty_D h
      exact ⟨rfl,rfl⟩
  | [x] =>
    cases b with
    | true => exact t.one_B s h (by simp) he
    | false => have := h.length_D rfl; simp at this
  | x :: y :: dp =>
    by_cases hz : orbitDim (y :: dp) (bdLabel b).dualDescent = oddDimension (bdLabel b).dualDescent
    · obtain ⟨rfl,rfl,rfl⟩ := bd_mid_zero h hz
      obtain ⟨ha,hb⟩ := t.last_D h
      obtain ⟨hc,hd⟩ := s.last_D h
      exact t.last s h (.inr (by simp)) he (PBP.empty_eq ha hc (hb.trans hd.symm)) (choices_last_D h)
    have u := τ.isDescent_descended
    have u' := τ.descended.isDescent_descended
    have z := σ.isDescent_descended
    have z' := σ.descended.isDescent_descended
    have r := t.double h u u'
    have r' := s.double h z z'
    have hl := bd_rest h
    have hq' := hq.rest h
    obtain ⟨F,hF,_⟩ := r.det_singleton hl hq' w.epsilon
    obtain ⟨G,hG,_⟩ := r'.det_singleton hl hq' v.epsilon
    have ha := (t.input h (.inr (by simp))).epsilon_eq (s.input h (.inr (by simp))) he
    rw [t.standard h hq hz u u',s.standard h hq hz z z',PBP.standard_singleton _ _ hF,
      PBP.standard_singleton _ _ hG] at he
    simp only [List.perm_singleton, List.cons.injEq,Prod.mk.injEq,true_and,and_true] at he
    obtain ⟨hs,rfl⟩ := stitch_recover ha he
    obtain ⟨hw,hp⟩ := r.cancel r' hl (t.bit h hq) (s.bit h hq) (by rw [hF,hG])
    obtain ⟨hd,hv⟩ := lemma_11_13 hl hq' r r' hp
    exact ⟨prop_11_4_injective t.special s.special t.orthogonal (t.type.trans s.type.symm)
      u u' z (by rw [hd]; exact z') ((bd_tail h t.paint).perm (bd_tail h s.paint) hs ha),
      PPSet.recover hw hv⟩

end DualPart
