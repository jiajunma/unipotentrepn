import CombUnipotent.MYD.ACInjectionFocus

/-! # Recovering the tail data for the next double descent -/

namespace DualPart
open BMSZ.Orbit BMSZ.Orbit.SYD ACResult
variable {dp : DualPart} {b p : Bool} {τ σ : PBP} {w v : PPSet}

/-- The information passed through one step. A complete surviving family
suffices when the two tail multisets agree. -/
structure BDMatch (τ : PBP) (w : PPSet) (σ : PBP) (v : PPSet) : Prop where
  sign : τ.epsilon = σ.epsilon
  weights : τ.paperTailSignature = σ.paperTailSignature
  common : (τ.cycle w).CommonMark (σ.cycle v)

theorem BDParam.match_of_perm (t : BDParam dp b τ w) (s : BDParam dp b σ v)
    (h : OrbitInput dp (bdLabel b)) (hg : TailGap dp)
    (hp : (τ.cycle w).Perm (σ.cycle v)) : BDMatch τ w σ v := by
  have hc := commonMark_of_perm hp (cycle_nonzero (h.of_ordinary t.type.symm) t.mem).1
  by_cases hn : b = true ∨ dp ≠ []
  · have he := (t.input h hn).epsilon_eq (s.input h hn) hp
    exact ⟨he,lemma_11_10 h hn hg t s (.inl
      ⟨realize_perm (show (τ.cycle w).truncPlus.Perm (σ.cycle v).truncPlus from
        hp.filterMap _),he⟩),hc⟩
  · push Not at hn
    obtain ⟨hb,rfl⟩ := hn
    have he : b = false := by cases b <;> simp_all
    subst b
    obtain ⟨rfl,rfl⟩ := t.empty_D h
    obtain ⟨rfl,rfl⟩ := s.empty_D h
    exact ⟨rfl,rfl,hc⟩

theorem BDParam.match_of_cut (t : BDParam dp b τ w) (s : BDParam dp b σ v)
    (h : OrbitInput dp (bdLabel b)) (hn : dp ≠ []) (hg : TailGap dp)
    (he : τ.epsilon = σ.epsilon)
    (hp : ((τ.cycle w).cut p).Perm ((σ.cycle v).cut p)) (ha : (τ.cycle w).cut p ≠ []) :
    BDMatch τ w σ v :=
  ⟨he,t.tail_eq s h (.inr hn) hg he hp ha,
    commonMark_of_cut (τ.cycle_multiplicity w) (σ.cycle_multiplicity v) hp ha⟩

private theorem eps_plus (t : BDParam dp b τ w) (s : BDParam dp b σ v)
    (h : OrbitInput dp (bdLabel b)) (hn : dp ≠ []) (hh : first dp.tail.tail < first dp)
    (hp : (τ.cycle w).truncPlus.Perm (σ.cycle v).truncPlus)
    (he : τ.epsilon = 0) : σ.epsilon = 0 := by
  have ha := (t.input h (.inr hn)).minus_ne.mpr he
  obtain ⟨r,hr,hp',hm'⟩ := t.both h hh ha
  exact (s.input h (.inr hn)).minus_ne.mp ((truncMinus_ne_iff _).mpr
    ⟨r,cut_mem_transfer (p := true) hp hr hp',hm'⟩)

/-- At a tie above, a nonempty cut alone determines the tail bit. A
positive cut detects a simultaneous positive pair when the bit is zero. -/
theorem BDParam.match_of_inner_cut (t : BDParam dp b τ w) (s : BDParam dp b σ v)
    (h : OrbitInput dp (bdLabel b)) (hn : dp ≠ []) (hg : TailGap dp)
    (hh : first dp.tail.tail < first dp)
    (hp : ((τ.cycle w).cut p).Perm ((σ.cycle v).cut p)) (ha : (τ.cycle w).cut p ≠ []) :
    BDMatch τ w σ v := by
  refine t.match_of_cut s h hn hg ?_ hp ha
  cases p
  · have hb : (σ.cycle v).cut false ≠ [] :=
      fun hz ↦ ha (List.length_eq_zero_iff.mp (by rw [hp.length_eq,hz]; rfl))
    exact ((t.input h (.inr hn)).minus_ne.mp ha).trans
      ((s.input h (.inr hn)).minus_ne.mp hb).symm
  · have hl := eps_plus t s h hn hh hp
    have hr := eps_plus s t h hn hh hp.symm
    omega

theorem BDMatch.quasi (hm : BDMatch τ w σ v)
    (h : OrbitInput dp (bdLabel b)) (hq : Quasi dp (bdLabel b))
    (t : BDParam dp b τ w) (s : BDParam dp b σ v) : τ = σ ∧ w = v := by
  apply lemma_11_13 h hq t s
  obtain ⟨z,hn,hp⟩ := hm.common
  obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil _ hn
  have hl := (List.mem_filter.mp hr).1
  have hr' := (List.mem_filter.mp (hp.mem_iff.mp hr)).1
  obtain ⟨E,he,_⟩ := t.singleton h hq
  obtain ⟨F,hf,_⟩ := s.singleton h hq
  rw [he,List.mem_singleton] at hl
  rw [hf,List.mem_singleton] at hr'
  rw [he,hf,← hl,← hr']

end DualPart
