import CombUnipotent.MYD.ACInjectionBD

/-! # Injectivity in C and M without a restriction at the first pair -/

namespace ACResult
variable {L R : ACResult} {s : ℤ × ℤ} {j : ℤ}

/-- The naive descent signatures separate the two summands, even if
the negative truncation was empty. -/
theorem split_perm (hl : L.HasSign s) (hr : R.HasSign s)
    (hp : (L.truncPlus.cmAugment j 0 ++ L.truncMinus.cmAugment j 0).Perm
      (R.truncPlus.cmAugment j 0 ++ R.truncMinus.cmAugment j 0)) :
    L.truncPlus.Perm R.truncPlus ∧ L.truncMinus.Perm R.truncMinus := by
  let test := fun r ↦ decide ((descentSign r).1 = s.1-1)
  have ha (A : ACResult) (h : A.HasSign s) (b : Bool) :
      (A.truncPlus.cmAugment j 0 ++ A.truncMinus.cmAugment j 0).filter
        (fun r ↦ test r == b) =
      if b then A.truncPlus.cmAugment j 0 else A.truncMinus.cmAugment j 0 := by
    have hu (r : ℤ × ILS) (hm : r ∈ A.truncPlus.cmAugment j 0) : test r = true := by
      simp [test,h.plus.cmAugment r hm]
    have hv (r : ℤ × ILS) (hm : r ∈ A.truncMinus.cmAugment j 0) : test r = false := by
      simp [test,h.minus.cmAugment r hm]; omega
    rw [List.filter_append]
    cases b
    · rw [List.filter_eq_nil_iff.mpr (fun r hm ↦ by simp [hu r hm]),
        List.filter_eq_self.mpr (fun r hm ↦ by simp [hv r hm]),List.nil_append]
      rfl
    · rw [List.filter_eq_self.mpr (fun r hm ↦ by simp [hu r hm]),
        List.filter_eq_nil_iff.mpr (fun r hm ↦ by simp [hv r hm]),List.append_nil]
      rfl
  have hh (b : Bool) := hp.filter fun r ↦ test r == b
  have hu := hh true
  have hv := hh false
  rw [ha L hl,ha R hr] at hu hv
  exact ⟨cmAugment_inj j 0 hu,cmAugment_inj j 0 hv⟩

end ACResult

namespace DualPart
open BMSZ.Orbit
variable {dp : DualPart} {x : ℕ} {γ : RootType} {τ σ ρ η : PBP} {w v : PPSet}

private theorem cm_tie_recover (h : OrbitInput (x :: dp) γ) (hm : γ = .C ∨ γ = .M)
    (ht : (τ,w) ∈ extended (x :: dp) γ) (hs : (σ,v) ∈ extended (x :: dp) γ)
    (u : τ.IsDescent ρ) (z : σ.IsDescent η) (hn : τ.depth ≠ 0) (hn' : σ.depth ≠ 0)
    (hp : (τ.cycle w).Perm (σ.cycle v)) (he : x = first dp)
    (hg : PairGap dp (bdLabel (decide (γ = .M)))) :
    BDMatch ρ (w.descend γ) η (v.descend γ) := by
  have hsig := descent_sign_recover h hm ht hs u z hn hn' hp
  have hτ := ((mem_extended _ _ _ _).mp ht).2.1
  have hσ := ((mem_extended _ _ _ _).mp hs).2.1
  have ha := cm_split (hτ.symm ▸ h) (hτ.symm ▸ ht) (hτ.symm ▸ hm) u hn he
  have hb := cm_split (hσ.symm ▸ h) (hσ.symm ▸ hs) (hσ.symm ▸ hm) z hn' he
  have hplus := cm_tie_plus (hτ.symm ▸ h) (hτ.symm ▸ ht) (hτ.symm ▸ hm) u he
  rw [hτ] at hplus ha
  rw [hσ,← hsig] at hb
  have hl : (ρ.cycle (w.descend γ)).HasSign (↑ρ.signature.1,↑ρ.signature.2) :=
    fun r hr ↦ (ρ.cycle_valid_sign _ r hr).2
  have hr : (η.cycle (v.descend γ)).HasSign (↑η.signature.1,↑η.signature.2) :=
    fun r hr ↦ (η.cycle_valid_sign _ r hr).2
  rw [← hsig] at hr
  obtain ⟨hu,hv⟩ := ACResult.split_perm hl hr (ha.symm.trans (hp.trans hb))
  have r := cm_bd_param h hm ht u
  have r' := cm_bd_param h hm hs z
  have hi := h.tail
  rw [cm_bd_eq hm] at hi
  have hne : dp ≠ [] := by rintro rfl; exact h.head_pos.ne' he
  refine r.match_of_cut (p := true) r' hi hne hg.tailGap ?_ hu hplus
  have hzero : ρ.epsilon = 0 ↔ η.epsilon = 0 := by
    rw [← (r.input hi (.inr hne)).minus_ne,← (r'.input hi (.inr hne)).minus_ne]
    simp only [ne_eq,← List.length_eq_zero_iff,hv.length_eq]
  omega

/-- The gap condition concerns only pairs of the descended B or D partition.
There is no restriction on the first four rows in the original C or M input. -/
theorem cm_recover (h : OrbitInput dp γ) (hm : γ = .C ∨ γ = .M)
    (hg : PairGap dp.tail (bdLabel (decide (γ = .M))))
    (ht : (τ,w) ∈ extended dp γ) (hs : (σ,v) ∈ extended dp γ)
    (he : (τ.cycle w).realize = (σ.cycle v).realize) : τ = σ ∧ w = v := by
  by_cases hz : orbitDim dp γ = oddDimension γ
  · have hw := (extended_iff.mp ht).2
    have hv := (extended_iff.mp hs).2
    rw [cm_zero_selection h hm hz,Finset.mem_singleton] at hw hv
    exact ⟨PBP.empty_eq ((depth_iff h ht).mpr hz) ((depth_iff h hs).mpr hz)
      (((mem_extended _ _ _ _).mp ht).2.1.trans ((mem_extended _ _ _ _).mp hs).2.1.symm),
      hw.trans hv.symm⟩
  cases dp with
  | nil => exact (hz ((depth_iff h ht).mp (empty_depth h ht))).elim
  | cons x dp =>
    have u := τ.isDescent_descended
    have z := σ.isDescent_descended
    have hn := mt (depth_iff h ht).mp hz
    have hn' := mt (depth_iff h hs).mp hz
    have hp := (realize_eq_iff_perm h ht h hs rfl).mp he
    have hi := h.tail
    rw [cm_bd_eq hm] at hi
    rw [List.tail_cons] at hg
    have r := cm_bd_param h hm ht u
    have r' := cm_bd_param h hm hs z
    have hc : BDMatch τ.descended (w.descend γ) σ.descended (v.descend γ) := by
      by_cases hx : x = first dp
      · exact cm_tie_recover h hm ht hs u z hn hn' hp hx hg
      · exact r.match_of_perm r' hi hg.tailGap (cm_strict_recover h hm ht hs u z hn hn' hp hx).2
    obtain ⟨hd,hv⟩ := hc.recover hi hg r r'
    rw [PPSet.descend_symplectic hm,PPSet.descend_symplectic hm] at hv
    exact ⟨cm_injective hm (extended_iff.mp ht).1 (extended_iff.mp hs).1 u (hd.symm ▸ z),
      PPSet.recover (prop_11_17_b h hm ht hs u z he).2 hv⟩

theorem cmCycle_injective (h : OrbitInput dp γ) (hm : γ = .C ∨ γ = .M)
    (hg : PairGap dp.tail (bdLabel (decide (γ = .M)))) : Function.Injective (cmCycle dp γ) := by
  rintro ⟨⟨τ,w⟩,ht⟩ ⟨⟨σ,v⟩,hs⟩ he
  obtain ⟨ha,hb⟩ := cm_recover h hm hg ht hs he
  exact Subtype.ext (Prod.ext ha hb)

end DualPart
