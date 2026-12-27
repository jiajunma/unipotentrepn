import CombUnipotent.MYD.RepeatedSuffixPair

/-! # The repeated-row obstruction for all B and D suffixes

The two parameters use the empty primitive selection and have the same
total signature. For the positive test their full cycles already agree.
For the negative test the surviving negative cuts agree and are nonzero.
-/

namespace DualPart.RepeatedSuffix
open BMSZ.Orbit BMSZ.Orbit.SYD SignatureCounts
variable {dp : DualPart} {x y : ℕ} {b p : Bool} {τ σ : PBP} {A B : ACResult} {E : ILS}

private theorem matching (ha : A.truncMinus = [(1,E)])
    (hb : B.truncPlus = [(1,near E)])
    (hγ : τ.paperGammaTau = σ.paperGammaTau + 1) :
    A.truncMinus.intermediate τ 0 = B.truncPlus.intermediate σ 0 := by
  simp only [ha,hb,ACResult.intermediate,List.map_cons,List.map_nil,ILS.augment,rot_cons]
  rw [hγ,add_comm,rot_add]

private theorem common (ha : A.truncMinus = [(1,E)])
    (hb : B.truncPlus = [(1,near E)]) {z : ℕ}
    (ht : τ.paperTailSignature = ((z : ℤ)+1,if p then 0 else 1))
    (hs : σ.paperTailSignature = (↑z,if p then 1 else 2))
    (he : τ.epsilon = (if p then 1 else 0)) (he' : σ.epsilon = τ.epsilon) :
    ∃ F : ILS, τ.minusCycle A = [(1,(↑z,if p then 0 else 1) :: F)] ∧
      σ.plusCycle B = [(1,(↑z,if p then 0 else 1) :: F)] := by
  have hγ : τ.paperGammaTau = σ.paperGammaTau + 1 := by
    rw [PBP.paperGammaTau,PBP.paperGammaTau,ht,hs]
    cases p <;> simp <;> omega
  have hc := matching ha hb hγ
  have hu : τ.minusCycle A = σ.plusCycle B := by
    rw [PBP.minusCycle,PBP.plusCycle,hc,ht,hs,he']
    cases p <;> simp
  rw [← hu]
  simp only [and_self]
  let G : ILS := (0,0) :: rot τ.paperGammaTau E
  cases p
  · refine ⟨G,?_⟩
    simp [PBP.minusCycle,ha,ACResult.intermediate,ILS.augment,rot_cons,ht,he,
      ACResult.family,ACResult.augment,G]
  · refine ⟨(sign true ((0,0) :: G)).tail,?_⟩
    simp [PBP.minusCycle,ha,ACResult.intermediate,ILS.augment,rot_cons,ht,he,
      ACResult.family,ACResult.augment,ACResult.twistBD,G,sign,ILS.twistBD,
      List.mapIdx_cons,ILS.twistBDRow]

/-- The common surviving term after the selected cut. -/
def result (p : Bool) (z : ℕ) (F : ILS) : ACResult :=
  [(1,((z : ℤ) - (if p then 1 else 0),0) :: F)]

private theorem survive {z : ℕ} (hz : 0 < z) (F : ILS) :
    ACResult.cut [(1,((z : ℤ),if p then 0 else 1) :: F)] p = result p z F := by
  have h : (1 : ℤ) ≤ z := by omega
  cases p <;> simp [ACResult.cut,ACResult.truncPlus,ACResult.truncMinus,result,h]

private theorem combine {z : ℕ} (hz : 0 < z)
    (hl : (τ.cycle ∅).Perm (τ.plusCycle A ++ τ.minusCycle A))
    (hr : (σ.cycle ∅).Perm (σ.plusCycle B ++ σ.minusCycle B))
    (ha : A.truncMinus = [(1,E)]) (hb : B.truncPlus = [(1,near E)]) (hn : B.truncMinus = [])
    (ht : τ.paperTailSignature = ((z : ℤ)+1,if p then 0 else 1))
    (hs : σ.paperTailSignature = (↑z,if p then 1 else 2))
    (he : τ.epsilon = (if p then 1 else 0)) (he' : σ.epsilon = τ.epsilon) :
    ∃ F, (τ.cycle ∅).cut p = result p z F ∧ (σ.cycle ∅).cut p = result p z F ∧
      (p = true → τ.cycle ∅ = σ.cycle ∅) := by
  obtain ⟨F,hu,hv⟩ := common ha hb ht hs he he'
  have hnil : σ.minusCycle B = [] := by
    simp [PBP.minusCycle,hn,ACResult.family,ACResult.intermediate,ACResult.augment,ACResult.twistBD]
  rw [hnil,List.append_nil,hv,List.perm_singleton] at hr
  refine ⟨F,?_,by rw [hr,survive hz],?_⟩
  · cases p
    · have hh : (τ.plusCycle A).truncMinus = [] := by
        by_contra hm
        change (τ.plusCycle A).truncMinus ≠ [] at hm
        rw [PBP.plusCycle,ACResult.family_minus,ht] at hm
        simp at hm
      have hperm : (τ.cycle ∅).truncMinus.Perm
          (τ.plusCycle A ++ τ.minusCycle A).truncMinus := hl.filterMap _
      have hk : (τ.minusCycle A).truncMinus = result false z F := by rw [hu]; exact survive (p := false) hz F
      unfold ACResult.truncMinus at hperm hh hk
      rw [List.filterMap_append,hh,List.nil_append,hk,result,List.perm_singleton] at hperm
      exact hperm
    · have hh : τ.plusCycle A = [] := by simp [PBP.plusCycle,ht,ACResult.family]
      rw [hh,List.nil_append,hu,List.perm_singleton] at hl
      rw [hl,survive hz]
  · rintro rfl
    have hh : τ.plusCycle A = [] := by simp [PBP.plusCycle,ht,ACResult.family]
    rw [hh,List.nil_append,hu,List.perm_singleton] at hl
    exact hl.trans hr.symm

private theorem result_ne (p : Bool) (z : ℕ) (F : ILS) : (result p z F).realize ≠ 0 := by
  have hu : (result p z F).UnitCoeffs := by
    intro r hr
    rw [result,List.mem_singleton] at hr
    rw [hr]
  exact (ACResult.realize_ne_zero hu).mpr (List.cons_ne_nil _ _)

/-- Counterexamples have the same total signature, empty selection and a
common singleton truncation. In the positive case the whole cycles agree. -/
structure Witness (dp : DualPart) (b p : Bool) (τ σ : PBP) : Prop where
  left : BDParam dp b τ ∅
  right : BDParam dp b σ ∅
  same : SameCut p τ ∅ σ ∅
  signature : τ.signature = σ.signature
  larger : σ.paperTailSignature.1 < τ.paperTailSignature.1
  nonzero : ((τ.cycle ∅).cut p).realize ≠ 0
  single : ∃ E : ILS, (τ.cycle ∅).cut p = [(1,E)] ∧ (σ.cycle ∅).cut p = [(1,E)]
  full : p = true → τ.cycle ∅ = σ.cycle ∅

theorem witness (h : OrbitInput (x :: y :: y :: y :: y :: dp) (bdLabel b))
    (hp : p = false → y < x) :
    ∃ τ σ, Witness (x :: y :: y :: y :: y :: dp) b p τ σ := by
  obtain ⟨E,⟨a,ha,hda,hma⟩,⟨a',ha',hra,hpa,hna⟩⟩ := pair (bd_rest h) .near
  let z := x-y+p.toNat
  let r := (!p).toNat
  let c : TailClass := if p then .RC else .DD
  have he := h.head_mod.trans (h.row_mod y (by simp)).symm
  have hl := h.head_ge
  have hz : 0 < z := by cases p <;> simp [z] at hp ⊢; omega
  have h₁ : (z+1,r) ∈ (tailD ((x-y)/2+1)).get c := by
    rw [mem_tailD]
    cases p <;> simp [Range,c,z,r] <;> omega
  have h₂ : (z,r+1) ∈ (tailD ((x-y)/2+1)).get c := by
    rw [mem_tailD]
    cases p <;> simp [Range,c,z,r] at hz ⊢ <;> omega
  obtain ⟨τ,t,_,ht,he₁,hcy⟩ := balanced h ha c (z+1,r) h₁ (.inl hda)
  obtain ⟨σ,s,_,hs,he₂,hcy'⟩ := balanced h ha' c (z,r+1) h₂
    (.inr ⟨hra,by cases p <;> simp [HasSC,c,r]⟩)
  have ht' : τ.paperTailSignature = ((z : ℤ)+1,if p then 0 else 1) := by
    rw [ht]; cases p <;> simp [r]
  have hs' : σ.paperTailSignature = (↑z,if p then 1 else 2) := by
    rw [hs]; cases p <;> simp [r]
  have hε : τ.epsilon = (if p then 1 else 0) := by rw [he₁]; cases p <;> rfl
  obtain ⟨F,hτ,hσ,hf⟩ := combine (p := p) hz hcy hcy' hma hpa hna ht' hs' hε (he₂.trans he₁.symm)
  have hne : ((τ.cycle ∅).cut p).realize ≠ 0 := by rw [hτ]; exact result_ne _ _ _
  have hperm : ((τ.cycle ∅).cut p).Perm ((σ.cycle ∅).cut p) := by rw [hτ,hσ]
  have hcmp : SameCut p τ ∅ σ ∅ :=
    ⟨ACResult.realize_perm hperm,by split; exact he₁.trans he₂.symm; exact hne⟩
  refine ⟨τ,σ,t,s,hcmp,?_,by simp [ht',hs'],hne,⟨_,hτ,hσ⟩,hf⟩
  obtain ⟨u,hu,hv⟩ := ACResult.cut_ne.mp
    (show (τ.cycle ∅).cut p ≠ [] by rw [hτ]; exact List.cons_ne_nil _ _)
  have hu' := ACResult.cut_mem_transfer hperm hu hv
  have hh := (τ.cycle_valid_sign ∅ u hu).2.symm.trans (σ.cycle_valid_sign ∅ u hu').2
  simp only [Prod.mk.injEq,Int.natCast_inj] at hh
  exact Prod.ext hh.1 hh.2

/-- The conditions of the boundary analysis suffice on every suffix. -/
theorem witness_of_rows (h : OrbitInput dp (bdLabel b))
    (he : row dp 2 = row dp 5) (hy : 0 < row dp 5)
    (hp : p = false → row dp 2 < row dp 1) :
    ∃ τ σ, Witness dp b p τ σ := by
  have h₂ := row_le dp (show 2 ≤ 3 by decide)
  have h₃ := row_le dp (show 3 ≤ 4 by decide)
  have h₄ := row_le dp (show 4 ≤ 5 by decide)
  simp only [row,h.regular] at he hy hp h₂ h₃ h₄
  match dp with
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] => simp [List.getD] at hy
  | x :: y :: u :: v :: z :: rest =>
    change y = z at he
    change u ≤ y at h₂
    change v ≤ u at h₃
    change z ≤ v at h₄
    have hu : u = y := by omega
    have hv : v = y := by omega
    subst u v z
    exact witness h hp

end DualPart.RepeatedSuffix

namespace DualPart
open BMSZ.Orbit BMSZ.Orbit.SYD
variable {dp : DualPart} {b p : Bool}

def CutCollision (dp : DualPart) (b p : Bool) : Prop :=
  ∃ τ σ w v, BDParam dp b τ w ∧ BDParam dp b σ v ∧ SameCut p τ w σ v ∧
    τ.paperTailSignature ≠ σ.paperTailSignature

def CycleTailCollision (dp : DualPart) (b : Bool) : Prop :=
  ∃ τ σ w v, BDParam dp b τ w ∧ BDParam dp b σ v ∧
    (τ.cycle w).realize = (σ.cycle v).realize ∧ τ.paperTailSignature ≠ σ.paperTailSignature

/-- Exact range of counterexamples for the two truncations. -/
theorem cut_collision_iff (h : OrbitInput dp (bdLabel b)) (hn : b = true ∨ dp ≠ []) :
    CutCollision dp b p ↔ row dp 2 = row dp 5 ∧ 0 < row dp 5 ∧
      (p = false → row dp 2 < row dp 1) := by
  constructor
  · rintro ⟨τ,σ,w,v,t,s,hc,hne⟩
    rcases (classify_cut h hn t s hc).resolve_left hne with hh | hh <;>
      exact ⟨hh.tied,hh.positive,hh.strict⟩
  · rintro ⟨he,hy,hp⟩
    obtain ⟨τ,σ,t⟩ := RepeatedSuffix.witness_of_rows h he hy hp
    exact ⟨τ,σ,∅,∅,t.left,t.right,t.same,fun eq ↦ t.larger.ne (congrArg Prod.fst eq.symm)⟩

/-- Full integral cycles fail to determine the tail exactly at a positive
four-row tie, even with both primitive selections empty. -/
theorem cycle_tail_collision_iff (h : OrbitInput dp (bdLabel b)) (hn : b = true ∨ dp ≠ []) :
    CycleTailCollision dp b ↔ row dp 2 = row dp 5 ∧ 0 < row dp 5 := by
  constructor
  · rintro ⟨τ,σ,w,v,t,s,he,hne⟩
    have ht := t.input h hn
    have hs := s.input h hn
    have hp := (realize_eq_iff_perm ht.valid ht.mem hs.valid hs.mem
      (bvCols_of_ordinary (t.type.trans s.type.symm) dp)).mp he
    have ha : (τ.cycle w).truncPlus.Perm (σ.cycle v).truncPlus := hp.filterMap _
    have hc : SameCut true τ w σ v := ⟨ACResult.realize_perm ha,ht.epsilon_eq hs hp⟩
    obtain ⟨hh,hy,_⟩ := (cut_collision_iff h hn (p := true)).mp ⟨τ,σ,w,v,t,s,hc,hne⟩
    exact ⟨hh,hy⟩
  · rintro ⟨he,hy⟩
    obtain ⟨τ,σ,t⟩ := RepeatedSuffix.witness_of_rows h he hy (p := true) (by simp)
    exact ⟨τ,σ,∅,∅,t.left,t.right,congrArg ACResult.realize (t.full rfl),
      fun eq ↦ t.larger.ne (congrArg Prod.fst eq.symm)⟩

theorem cycle_tail_recovery_iff (h : OrbitInput dp (bdLabel b)) (hn : b = true ∨ dp ≠ []) :
    (∀ τ σ w v, BDParam dp b τ w → BDParam dp b σ v →
      (τ.cycle w).realize = (σ.cycle v).realize → τ.paperTailSignature = σ.paperTailSignature) ↔
    TailGap dp := by
  have hh := (cycle_tail_collision_iff h hn).trans (no_tailGap_iff dp).symm
  rw [← not_iff_not,← hh]
  simp [CycleTailCollision]

end DualPart
