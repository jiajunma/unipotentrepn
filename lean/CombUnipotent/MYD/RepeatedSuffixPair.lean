import CombUnipotent.MYD.RepeatedSuffixLift

/-! # Crossing a repeated block of arbitrary length in an orthogonal partition -/

namespace DualPart.RepeatedSuffix
open BMSZ.Orbit BMSZ.Orbit.SYD SignatureCounts
variable {dp : DualPart} {x y n : ℕ} {b : Bool} {E : ILS}

def Triple (dp : DualPart) : Prop := ∃ y rest, dp = y :: y :: y :: rest

private theorem full_empty (h : OrbitInput [] (bdLabel b)) (a : Bool) : Full [] b a := by
  cases b
  · exact ⟨emptyD,emptyD_mem,[],emptyD.cycle_empty _ (emptyD.depth_zero.mpr ⟨rfl,rfl⟩),
      by cases a <;> rfl⟩
  · exact Ready.full ⟨1,_,supply_column h ((bd_one_column h).mpr (.inl ⟨rfl,by simp⟩))
      (by rw [bvDiagram_card]; rfl) Nat.one_pos⟩

/-- The singleton family exists at either determinant sign. The first mark has
size at least two unless the first three rows coincide. -/
theorem supply {dp : DualPart} {x : ℕ} (a : Bool) (h : OrbitInput (x :: dp) (bdLabel b)) :
    ∃ n F, Supply (x :: dp) b a n F ∧ (n = 1 → Triple (x :: dp)) := by
  cases dp with
  | nil =>
    have hb : b = true := by
      cases b
      · have := h.length_D rfl
        simp at this
      · rfl
    subst b
    have hh := h.head_pos
    exact ⟨x+1,_,supply_column h ((bd_one_column h).mpr (.inl ⟨rfl,by simp⟩))
      (by rw [bvDiagram_card]; simp [orbitDim,bdLabel]) (by omega),by intro; omega⟩
  | cons y dp =>
    by_cases hg : y = first dp
    · cases dp with
      | nil => exact ((show y ≠ 0 from h.tail.head_pos.ne') hg).elim
      | cons z dp =>
        rw [first_cons] at hg
        subst z
        obtain ⟨n,F,hF,_⟩ := supply (!a) (bd_rest h)
        obtain ⟨G,hG⟩ := supply_balanced (a := a) h (Ready.active ⟨n,F,hF⟩)
        refine ⟨_,_,hG,fun hn ↦ ⟨y,dp,?_⟩⟩
        have := h.head_ge
        have := h.head_mod.trans (h.row_mod y (by simp)).symm
        have : x = y := by omega
        rw [this]
    by_cases hm : orbitDim (y :: dp) (bdLabel b).dualDescent = oddDimension (bdLabel b).dualDescent
    · obtain ⟨rfl,rfl,rfl⟩ := bd_mid_zero h hm
      have := h.head_pos
      exact ⟨x+1,_,supply_column h ((bd_one_column h).mpr (.inr ⟨rfl,_,rfl⟩))
        (by rw [bvDiagram_card]; simp [orbitDim,bdLabel]) (by omega),by intro; omega⟩
    have hF : Full dp b (!a) := by
      cases dp with
      | nil => exact full_empty (bd_rest h) _
      | cons z dp =>
        obtain ⟨n,F,hF,_⟩ := supply (!a) (bd_rest h)
        exact Ready.full ⟨n,F,hF⟩
    obtain ⟨G,hG⟩ := supply_plain (a := a) h hg hm hF
    exact ⟨_,_,hG,by intro; omega⟩
termination_by dp.length
decreasing_by all_goals subst_vars; simp

theorem neg_lift (h : OrbitInput (y :: y :: y :: dp) (bdLabel b))
    (he : Neg (y :: dp) b E) : Neg (y :: y :: y :: dp) b (pad E) := by
  obtain ⟨ρ,hr,hc,hm⟩ := he
  obtain ⟨τ,t,ht,hw,hε,hp⟩ := balanced h hr .DD (1,1)
    (by simp [mem_tailD,Range]) (.inl hc)
  have hh : (τ.plusCycle (ρ.cycle ∅)).truncMinus = [] := by
    by_contra hn
    change (τ.plusCycle (ρ.cycle ∅)).truncMinus ≠ [] at hn
    rw [PBP.plusCycle,ACResult.family_minus,hw] at hn
    simp at hn
  have hj : τ.paperGammaTau = 0 := by rw [PBP.paperGammaTau,hw]; rfl
  have hk : (τ.minusCycle (ρ.cycle ∅)).truncMinus = [(1,pad E)] := by
    rw [PBP.minusCycle,hm]
    simp [ACResult.intermediate,ILS.augment,rot_cons,hj,ACResult.family,hw,hε,
      ACResult.augment,ACResult.truncMinus,pad]
  have hs : (τ.cycle ∅).truncMinus.Perm
      (τ.plusCycle (ρ.cycle ∅) ++ τ.minusCycle (ρ.cycle ∅)).truncMinus := hp.filterMap _
  unfold ACResult.truncMinus at hs hh hk
  rw [List.filterMap_append,hh,List.nil_append,hk] at hs
  exact ⟨τ,t.paint,ht,List.perm_singleton.mp hs⟩

private theorem pos_of_cycle {τ : PBP} (ht : τ ∈ bdList dp b ∅) (hc : tailClass τ = .RC)
    (hp : τ.cycle ∅ = [(1,sign true ((1,0) :: (0,0) :: E))]) :
    Pos dp b (sign true (pad E)) := by
  simpa [pad] using positive_cycle (p := 1) (q := 0) (F := (0,0) :: E) Nat.one_pos ht hc hp

theorem pos_lift (h : OrbitInput (y :: y :: y :: dp) (bdLabel b))
    (he : Pos (y :: dp) b E) : Pos (y :: y :: y :: dp) b (sign true (pad E)) := by
  obtain ⟨ρ,hr,hc,hp,hm⟩ := he
  obtain ⟨τ,t,ht,hw,hε,hs⟩ := balanced h hr .RC (1,1)
    (by simp [mem_tailD,Range]) (.inr ⟨hc,by simp [HasSC]⟩)
  have hj : τ.paperGammaTau = 0 := by rw [PBP.paperGammaTau,hw]; rfl
  have hh : τ.minusCycle (ρ.cycle ∅) = [] := by
    simp [PBP.minusCycle,hm,ACResult.family,ACResult.intermediate,ACResult.augment,ACResult.twistBD]
  rw [hh,List.append_nil,PBP.plusCycle,hp] at hs
  refine pos_of_cycle t.paint ht ?_
  have he : (ACResult.intermediate [(1,E)] τ 0).family τ.paperTailSignature.1
      (τ.paperTailSignature.2 - 1) τ.epsilon = [(1,sign true ((1,0) :: (0,0) :: E))] := by
    simp [ACResult.intermediate,ILS.augment,rot_cons,hj,ACResult.family,hw,hε,
      ACResult.augment,ACResult.twistBD,sign]
  rw [he,List.perm_singleton] at hs
  exact hs

theorem turn (h : OrbitInput (y :: y :: y :: dp) (bdLabel b))
    (he : Neg (y :: dp) b E) : Pos (y :: y :: y :: dp) b (sign true (pad (near E))) := by
  obtain ⟨ρ,hr,hc,hm⟩ := he
  obtain ⟨τ,t,ht,hw,hε,hs⟩ := balanced h hr .RC (2,0)
    (by simp [mem_tailD,Range]) (.inl hc)
  have hj : τ.paperGammaTau = 1 := by rw [PBP.paperGammaTau,hw]; rfl
  have hh : τ.plusCycle (ρ.cycle ∅) = [] := by simp [PBP.plusCycle,hw,ACResult.family]
  rw [hh,List.nil_append,PBP.minusCycle,hm] at hs
  refine pos_of_cycle t.paint ht ?_
  have he : (ACResult.intermediate [(1,E)] τ 0).family (τ.paperTailSignature.1-1)
      τ.paperTailSignature.2 τ.epsilon = [(1,sign true ((1,0) :: (0,0) :: near E))] := by
    simp [ACResult.intermediate,ILS.augment,rot_cons,hj,ACResult.family,hw,hε,
      ACResult.augment,ACResult.twistBD,sign,near]
  rw [he,List.perm_singleton] at hs
  exact hs

theorem extend {f : Phase} (h : OrbitInput (y :: y :: y :: dp) (bdLabel b))
    (he : Pair (y :: dp) b f.next) : Pair (y :: y :: y :: dp) b f := by
  obtain ⟨E,hd,hp⟩ := he
  exact ⟨_,neg_lift h hd,by rw [← f.step]; exact pos_lift h hp⟩

/-- At the end of a block, use either the inner d twice or the companion
positive cut. Both choices lift to a positive cut by the two-step identity. -/
theorem start (h : OrbitInput (y :: y :: y :: dp) (bdLabel b))
    (hd : Neg (y :: dp) b E) (hs : sign true E = E) (hp : Pos (y :: dp) b (far E))
    (f : Phase) : Pair (y :: y :: y :: dp) b f := by
  refine ⟨_,neg_lift h hd,?_⟩
  rw [← f.step]
  cases f
  · rw [show Phase.near.next = .first from rfl,Phase.first_fixed hs]
    exact turn h hd
  · exact pos_lift h hp
  · rw [show Phase.far.next = .second from rfl,Phase.second_fixed hs]
    exact pos_lift h hp
  · exact turn h hd

/-- Any partition beginning with three equal positive rows admits each of
the four relative signs between its two singleton cuts. -/
theorem pair {dp : DualPart} (h : OrbitInput (y :: y :: y :: dp) (bdLabel b))
    (f : Phase) : Pair (y :: y :: y :: dp) b f := by
  have hi := bd_rest h
  by_cases hh : Triple (y :: dp)
  · obtain ⟨z,rs,he⟩ := hh
    obtain ⟨rfl,rfl⟩ := List.cons.inj he
    exact extend h (pair hi f.next)
  obtain ⟨n,F,hF,hn⟩ := supply true hi
  have := hF.positive
  obtain ⟨E,hd,hs,hp⟩ := hF.finish (by have := mt hn hh; omega)
  exact start h hd hs hp f
termination_by dp.length
decreasing_by subst_vars; simp

end DualPart.RepeatedSuffix
