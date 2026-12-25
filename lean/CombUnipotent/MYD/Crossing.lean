import CombUnipotent.MYD.TailBranches

/-! # Lemma 11.9 and exclusion of crossed branches in Lemma 11.10 -/

namespace DualPart
open BMSZ.Orbit BMSZ.Orbit.SYD
variable {dp : DualPart} {b : Bool} {τ σ : PBP} {w v : PPSet}

theorem BDParam.width (t : BDParam dp b τ w) (h : OrbitInput dp (bdLabel b)) :
    (τ.cycle w).Width (bvCols dp (bdLabel b)).length := by
  rw [← bvCols_of_ordinary t.type]
  exact cycle_width (h.of_ordinary t.type.symm) t.mem

/-- The obstruction on integral cycles, with a common character twist allowed. -/
theorem lemma_11_9 (h : OrbitInput dp (bdLabel b)) (t : BDParam dp b τ w) (s : BDParam dp b σ v)
    (hh : first dp.tail.tail < first dp) (k : ℤ) :
    let L := (τ.cycle w).truncMinus.cmAugment (k+1) 0
    let R := (σ.cycle v).truncPlus.cmAugment k 0
    L.realize = R.realize → L.realize = 0 := by
  dsimp only
  intro he
  have h₁ : (τ.cycle w).UnitCoeffs := (τ.cycle_multiplicity w).1
  have h₂ : (σ.cycle v).UnitCoeffs := (σ.cycle_multiplicity v).1
  have hp := (ACResult.realize_eq_iff_perm (h₁.truncMinus.cmAugment (k+1) 0)
    (h₂.truncPlus.cmAugment k 0) (((t.width h).cut false).cmAugment (k+1) 0)
    (((s.width h).cut true).cmAugment k 0)).mp he
  by_cases hn : (τ.cycle w).truncMinus = []
  · rw [hn]; rfl
  obtain ⟨z,hz,ha⟩ := ACResult.opposite_twists (R := σ.cycle v) (j := k+1) (k := k)
    rfl (t.both h hh hn)
  exact (ha (hp.mem_iff.mp hz)).elim

end DualPart

namespace PBP
open BMSZ.Orbit.SYD ACResult
variable {τ σ : PBP} {L R A B : ACResult} {r : ℤ × ILS} {p : Bool}

theorem plus_head (h : r ∈ τ.plusCycle A) : (mark r.2).1 = τ.paperTailSignature.1 := by
  rw [plusCycle] at h
  rw [mark_family h]

theorem minus_head (h : r ∈ τ.minusCycle A) : (mark r.2).1 = τ.paperTailSignature.1 - 1 := by
  rw [minusCycle] at h
  rw [mark_family h]

theorem cross (hl : L.Perm (τ.plusCycle A ++ τ.minusCycle A))
    (hr : R.Perm (σ.plusCycle B ++ σ.minusCycle B))
    (hlt : σ.paperTailSignature.1 < τ.paperTailSignature.1) (ha : r ∈ L) (hb : r ∈ R) :
    r ∈ τ.minusCycle A ∧ r ∈ σ.plusCycle B := by
  rcases List.mem_append.mp (hl.mem_iff.mp ha) with hx|hx <;>
    rcases List.mem_append.mp (hr.mem_iff.mp hb) with hy|hy
  · have := plus_head hx; have := plus_head hy; omega
  · have := plus_head hx; have := minus_head hy; omega
  · exact ⟨hx,hy⟩
  · have := minus_head hx; have := minus_head hy; omega

/-- For equal first marks in the two branches, membership forces a
match of the entire intermediate diagrams, including the second mark. -/
theorem intermediate_match {z : ℤ × ILS} (he : τ.epsilon = σ.epsilon)
    (hm : (z.1,ILS.outerPost ((τ.paperTailSignature.1 - 1,τ.paperTailSignature.2) :: z.2)
      τ.epsilon) ∈ σ.plusCycle B) :
    z ∈ B.truncPlus.cmAugment σ.paperGammaTau 0 := by
  obtain ⟨_,_,y,hy,hh⟩ := ACResult.mem_family.mp hm
  have hu := congrArg (fun r : ℤ × ILS ↦ ILS.outerPost r.2 σ.epsilon) hh
  simp only [he,ILS.outerPost_twice,List.cons.injEq] at hu
  have hyz : y = z := Prod.ext (Prod.mk.inj hh).1 hu.2
  subst y; exact hy

/-- If a cut survives on the minus branch, it survives there for every
intermediate input. One negative witness at length two excludes the crossing. -/
theorem no_cross (hl : L.Perm (τ.plusCycle A ++ τ.minusCycle A))
    (hr : R.Perm (σ.plusCycle B ++ σ.minusCycle B))
    (he : τ.epsilon = σ.epsilon)
    (hs : τ.paperTailSignature.1 + τ.paperTailSignature.2 =
      σ.paperTailSignature.1 + σ.paperTailSignature.2)
    (hh : A.truncMinus ≠ [] → ∃ r ∈ A, 0 < (mark r.2).1 ∧ 0 < (mark r.2).2)
    (hp : (L.cut p).Perm (R.cut p)) (hn : L.cut p ≠ []) :
    τ.paperTailSignature.1 ≤ σ.paperTailSignature.1 := by
  by_contra! hlt
  obtain ⟨r,ha,hv⟩ := cut_ne.mp hn
  have hmem := cross hl hr hlt ha (cut_mem_transfer hp ha hv)
  have hx := minus_head hmem.1
  have hy := plus_head hmem.2
  have hj : τ.paperGammaTau = σ.paperGammaTau + 1 := by unfold paperGammaTau; omega
  have hm := hmem.1
  rw [minusCycle] at hm
  rw [mark_family hm] at hv
  obtain ⟨h₁,h₂,y,hm',_⟩ := ACResult.mem_family.mp hm
  have hne : A.truncMinus ≠ [] := by
    intro hz; simp [ACResult.intermediate,hz] at hm'
  obtain ⟨z,hz,hout⟩ := opposite_twists (R := B) hj (hh hne)
  let d : ℤ × ILS := (z.1,ILS.outerPost
    ((τ.paperTailSignature.1-1,τ.paperTailSignature.2) :: z.2) τ.epsilon)
  have hd : d ∈ τ.minusCycle A := ACResult.mem_family.mpr ⟨h₁,h₂,z,hz,rfl⟩
  have hd' : d ∈ L := hl.mem_iff.mpr (List.mem_append_right _ hd)
  have ha' : live p (mark d.2) := by
    rw [minusCycle] at hd
    rw [mark_family hd]
    exact hv
  exact hout (intermediate_match he (cross hl hr hlt hd' (cut_mem_transfer hp hd' ha')).2)

end PBP
