import CombUnipotent.MYD.ACInjectionRows
import CombUnipotent.MYD.RepeatedSuffix

/-! # Lifting collisions of full cycles through an arbitrary prefix

Both parameters have empty primitive selection. The class of each lifted
tail is r or c, even at a tie of the next two rows.
-/

namespace DualPart
open BMSZ.Orbit BMSZ.Orbit.SYD SignatureCounts
variable {dp : DualPart} {b : Bool} {x y : ℕ} {τ σ ρ ν : PBP} {γ : RootType}

/-- The data needed to carry an orthogonal collision through another pair of rows. -/
structure ACCollision (dp : DualPart) (b : Bool) (τ σ : PBP) : Prop where
  left : BDParam dp b τ ∅
  right : BDParam dp b σ ∅
  leftClass : tailClass τ = .RC
  rightClass : tailClass σ = .RC
  distinct : τ ≠ σ
  signature : τ.signature = σ.signature
  cycle : τ.cycle ∅ = σ.cycle ∅

namespace ACCollision

private theorem rc (ht : τ.HasTail) (he : τ.epsilon = 1)
    (hp : 0 < τ.paperTailSignature.1) : tailClass τ = .RC := by
  rw [← τ.tailExp_cast] at hp
  have hd := ht.tailClass_d
  have hs := ht.tailClass_s
  cases hc : tailClass τ <;> simp [hc] at hd hs hp ⊢ <;> omega

theorem base (h : OrbitInput dp (bdLabel b)) (he : row dp 2 = row dp 5)
    (hy : 0 < row dp 5) : ∃ τ σ, ACCollision dp b τ σ := by
  obtain ⟨τ,σ,t⟩ := RepeatedSuffix.witness_of_rows h he hy (p := true) (by simp)
  have hn : b = true ∨ dp ≠ [] := .inr (by rintro rfl; simp [row,h.regular] at hy)
  have hh := t.left.boundary t.right h hn t.same t.larger
  have ht := t.left.input h hn
  have hs := t.right.input h hn
  have hep : τ.epsilon = 1 := hh.bit
  have heps : σ.epsilon = 1 := (t.same.epsilon ht hs).symm.trans hep
  have hpos := row_le dp (show 1 ≤ 2 by decide)
  refine ⟨τ,σ,t.left,t.right,rc ht.tail hep ?_,rc hs.tail heps ?_,
    fun h' ↦ t.larger.ne (congrArg (fun u : PBP ↦ u.paperTailSignature.1) h'.symm),
    t.signature,t.full rfl⟩
  · rw [hh.left]; simp only [↓reduceIte]; omega
  · rw [hh.right]; simp only [↓reduceIte]; omega

private theorem signature_lift (t : BDParam dp b τ ∅) (s : BDParam dp b σ ∅)
    (hsig : τ.descended.descended.signature = σ.descended.descended.signature)
    (htail : τ.paperTailSignature = σ.paperTailSignature) : τ.signature = σ.signature := by
  have he := t.type.trans s.type.symm
  obtain ⟨hP,hQ⟩ := t.special.same_shapes s.special he
  suffices hh : ((τ.signature.1 : ℤ),(τ.signature.2 : ℤ)) =
      ((σ.signature.1 : ℤ),(σ.signature.2 : ℤ)) by simpa [Prod.ext_iff] using hh
  rcases orthogonal_cases t.orthogonal he with ⟨hb,hb'⟩|⟨hd,hd'⟩
  · rw [PBP.twoStep_signature_B hb τ.isDescent_descended τ.descended.isDescent_descended
        (t.special.height_B hb),PBP.twoStep_signature_B hb' σ.isDescent_descended
        σ.descended.isDescent_descended (s.special.height_B hb'),hP,hsig,htail]
  · rw [PBP.twoStep_signature_D hd τ.isDescent_descended τ.descended.isDescent_descended,
        PBP.twoStep_signature_D hd' σ.isDescent_descended σ.descended.isDescent_descended,
        hQ,hsig,htail]

private theorem cm_lift_eq (h : OrbitInput dp γ) (hm : γ = .C ∨ γ = .M)
    (ht : (τ,∅) ∈ extended dp γ) (hs : (σ,∅) ∈ extended dp γ)
    (u : τ.IsDescent ρ) (v : σ.IsDescent ν) (he : ρ.cycle ∅ = ν.cycle ∅) :
    τ.signature = σ.signature ∧ τ.cycle ∅ = σ.cycle ∅ := by
  have h₁ := ((mem_extended _ _ _ _).mp ht).2
  have h₂ := ((mem_extended _ _ _ _).mp hs).2
  have hw : (∅ : PPSet) ∈ selections dp γ := Finset.mem_powerset.mpr (Finset.empty_subset _)
  have hg : τ.signature = σ.signature :=
    (signature_CM hm h.parity hw ⟨τ,h₁⟩).trans (signature_CM hm h.parity hw ⟨σ,h₂⟩).symm
  refine ⟨hg,?_⟩
  by_cases hz : orbitDim dp γ = oddDimension γ
  · rw [PBP.empty_eq ((depth_iff h ht).mpr hz) ((depth_iff h hs).mpr hz) (h₁.1.trans h₂.1.symm)]
  have h₀ : PPSet.descend ∅ γ = ∅ := by
    rw [PPSet.descend_symplectic hm]; ext; simp [PPSet.mem_descendCM]
  rw [u.cycle_step (mt (depth_iff h ht).mp hz),v.cycle_step (mt (depth_iff h hs).mp hz),
    h₁.1,h₂.1,hg,h₀,he]
  rcases hm with rfl | rfl <;> simp [AC.step]

private theorem middle (h : OrbitInput (x :: dp) (bdLabel b))
    (t : BDParam (x :: dp) b τ ∅) :
    (τ.descended,∅) ∈ extended dp (bdLabel b).dualDescent := by
  have hh := (descent_input (h.of_ordinary t.type.symm) t.mem τ.isDescent_descended).2
  rwa [PPSet.descend_orthogonal t.orthogonal,bd_mid_type t h τ.isDescent_descended] at hh

/-- Add two rows using the same outer tail on the two sides. -/
theorem lift (c : ACCollision dp b ρ ν) (h : OrbitInput (x :: y :: dp) (bdLabel b)) :
    ∃ τ σ, ACCollision (x :: y :: dp) b τ σ := by
  let u : Exponent := (2*((x-y)/2)+1,1)
  have hu : u ∈ (tailD ((x-y)/2+1)).get .RC := by rw [mem_tailD]; simp [u,Range]; omega
  have hs : HasSC .RC u := by simp [HasSC,u]
  obtain ⟨τ,t,ht,ha,hε,hda⟩ := RepeatedSuffix.lift h c.left.paint .RC u hu
    (fun _ ↦ .inr ⟨c.leftClass,hs⟩)
  obtain ⟨σ,s,hσ,hb,hδ,hdb⟩ := RepeatedSuffix.lift h c.right.paint .RC u hu
    (fun _ ↦ .inr ⟨c.rightClass,hs⟩)
  have hsig := signature_lift t s (by rw [hda,hdb,c.signature]) (ha.trans hb.symm)
  refine ⟨τ,σ,t,s,ht,hσ,?_,hsig,?_⟩
  · intro eq
    exact c.distinct (hda.symm.trans ((congrArg (fun v : PBP ↦ v.descended.descended) eq).trans hdb))
  have hm : (bdLabel b).dualDescent = .C ∨ (bdLabel b).dualDescent = .M := by
    cases b <;> decide
  have hmid := (cm_lift_eq h.tail hm (middle h t) (middle h s)
    τ.descended.isDescent_descended σ.descended.isDescent_descended (by rw [hda,hdb,c.cycle])).2
  rw [τ.isDescent_descended.cycle_step (bd_nonzero h t),
    σ.isDescent_descended.cycle_step (bd_nonzero h s),PPSet.descend_orthogonal t.orthogonal,
    PPSet.descend_orthogonal s.orthogonal,hmid,hsig,hε,hδ]
  rcases orthogonal_cases t.orthogonal (t.type.trans s.type.symm) with
    ⟨ha|ha,hb|hb⟩|⟨ha,hb⟩ <;> rw [ha,hb] <;> rfl


private theorem row_rest (h : OrbitInput (x :: y :: dp) (bdLabel b)) {i : ℕ} (hi : 0 < i) :
    row dp i = row (x :: y :: dp) (i+2) := by
  have ha := row_tail (y :: dp) hi
  have hb := row_tail (x :: y :: dp) (Nat.succ_pos i)
  rw [h.tail.regular,List.tail_cons] at ha
  rw [h.regular,List.tail_cons] at hb
  exact ha.trans hb

/-- A four-row tie at any positive even starting index gives two distinct
orthogonal parameters of the same signature and identical full cycles. -/
theorem of_rows (h : OrbitInput dp (bdLabel b)) (j : ℕ)
    (he : row dp (2*j+2) = row dp (2*j+5)) (hp : 0 < row dp (2*j+2)) :
    ∃ τ σ, ACCollision dp b τ σ := by
  induction j generalizing dp with
  | zero => exact base h he (hp.trans_eq he)
  | succ j ih =>
    rw [show 2*(j+1)+2 = 2*j+2+2 by omega] at he hp
    rw [show 2*(j+1)+5 = 2*j+5+2 by omega] at he
    match dp with
    | [] | [_] => simp [row,h.regular,List.getD] at hp
    | x :: y :: dp =>
      rw [← row_rest h (Nat.succ_pos (2*j+1))] at he hp
      rw [← row_rest h (Nat.succ_pos (2*j+4))] at he
      obtain ⟨_,_,c⟩ := ih (bd_rest h) he hp
      exact c.lift h

theorem of_not_gap (h : OrbitInput dp (bdLabel b)) (hn : ¬PairGap dp (bdLabel b)) :
    ∃ τ σ, ACCollision dp b τ σ := by
  unfold PairGap at hn
  push Not at hn
  obtain ⟨j,he,hp⟩ := hn
  rw [show (bdLabel b).pairStart j = 2*j+2 by cases b <;> rfl] at he hp
  exact of_rows h j he (Nat.pos_of_ne_zero hp)

private theorem cm_lift (h : OrbitInput (x :: dp) γ) (hm : γ = .C ∨ γ = .M)
    (t : BDParam dp (decide (γ = .M)) ρ ∅) (hc : tailClass ρ = .RC) :
    ∃ τ, (τ,∅) ∈ extended (x :: dp) γ ∧ τ.IsDescent ρ := by
  have hl : γ.IsLiftFrom ρ.γ := by
    have hu := t.type
    rw [← cm_bd_eq hm] at hu
    rcases hm with rfl|rfl <;> cases ha : ρ.γ <;>
      simp [RootType.IsLiftFrom,RootType.dualDescent,ha,ordinary] at hu ⊢
  have hn : ρ.paperTailSymbol ≠ some .s := by
    intro hs
    simp [tailClass,hs] at hc
  obtain ⟨τ,⟨ht,u⟩,_⟩ := (prop_11_16 h hm t.special hl).mpr (fun _ ↦ hn)
  exact ⟨τ,extended_iff.mpr ⟨ht,Finset.mem_powerset.mpr (Finset.empty_subset _)⟩,u⟩

/-- A final C or M lift is possible at a tie as well. -/
theorem cm (c : ACCollision dp (decide (γ = .M)) ρ ν)
    (h : OrbitInput (x :: dp) γ) (hm : γ = .C ∨ γ = .M) :
    ∃ τ σ, (τ,∅) ∈ extended (x :: dp) γ ∧ (σ,∅) ∈ extended (x :: dp) γ ∧
      τ ≠ σ ∧ τ.signature = σ.signature ∧ τ.cycle ∅ = σ.cycle ∅ := by
  obtain ⟨τ,ht,u⟩ := cm_lift h hm c.left c.leftClass
  obtain ⟨σ,hs,v⟩ := cm_lift h hm c.right c.rightClass
  refine ⟨τ,σ,ht,hs,?_,cm_lift_eq h hm ht hs u v c.cycle⟩
  rintro rfl
  exact c.distinct (u.unique v)

end ACCollision

/-- Necessity in types B and D, with the bit in (11.22) fixed to zero. -/
theorem bd_injective_pairGap (h : OrbitInput dp (bdLabel b))
    (hi : Function.Injective (bdCycle dp b)) : PairGap dp (bdLabel b) := by
  by_contra hn
  obtain ⟨τ,σ,c⟩ := ACCollision.of_not_gap h hn
  let a : BDExt dp b := ⟨(τ,∅),c.left⟩
  let d : BDExt dp b := ⟨(σ,∅),c.right⟩
  have he : bdCycle dp b (a,0) = bdCycle dp b (d,0) :=
    congrArg (fun L : ACResult ↦ ACResult.realize (L.pre 0)) c.cycle
  exact c.distinct (congrArg (fun r : BDExt dp b × Fin 2 ↦ r.1.val.1) (hi he))

/-- Necessity in types C and M. The relevant four-row blocks start at
row three or a later odd index. -/
theorem cm_injective_pairGap (h : OrbitInput dp γ) (hm : γ = .C ∨ γ = .M)
    (hi : Function.Injective (cmCycle dp γ)) : PairGap dp.tail (bdLabel (decide (γ = .M))) := by
  cases dp with
  | nil => intro j; simp [row,h.regular]
  | cons x dp =>
    by_contra hn
    have hh := h.tail
    rw [cm_bd_eq hm] at hh
    obtain ⟨_,_,c⟩ := ACCollision.of_not_gap hh hn
    obtain ⟨τ,σ,ht,hs,hne,_,he⟩ := c.cm h hm
    let a : CMExt (x :: dp) γ := ⟨(τ,∅),ht⟩
    let d : CMExt (x :: dp) γ := ⟨(σ,∅),hs⟩
    have hu : cmCycle (x :: dp) γ a = cmCycle (x :: dp) γ d := congrArg ACResult.realize he
    exact hne (congrArg (fun r : CMExt (x :: dp) γ ↦ r.val.1) (hi hu))

end DualPart
