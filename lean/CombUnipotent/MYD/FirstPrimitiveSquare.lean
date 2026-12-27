import CombUnipotent.MYD.FirstPrimitiveBV

/-! # The commutative square (11.29)

The first arrow splits off the selection bit and remembers the label
of the descended orthogonal painting. The vertical maps are the computed
cycles, including the determinant twist in (11.22).
-/

noncomputable section
namespace BMSZ.Orbit.MYD.FirstPrimitive
open SYD _root_.ILS _root_.ACResult DualPart
open scoped Classical

variable {γ : RootType} {dp : DualPart} {x : ℕ} {q : Signs} {v : MarkedCycle}

theorem lift_realize (J : ℤ × ℤ → ℤ) (xs : DualPart) {L : ACResult}
    {u : ℤ × ℤ} (h : L.HasSign u) :
    lift J xs L.realize = (L.cmAugment (J u) (n xs)).realize := by
  induction L with
  | nil => exact map_zero _
  | cons a L ih =>
    have h₁ := h a List.mem_cons_self
    have h₂ : ACResult.HasSign L u := fun b hb ↦ h b (List.mem_cons_of_mem _ hb)
    rw [show a :: L = [a] ++ L from rfl,realize_append,map_add,ih h₂]
    have he : realize [a] = a.1 • generator a.2 := by
      simp [realize,generator,Finsupp.smul_single]
    rw [he,map_zsmul,lift_generator]
    simp only [realize,cmAugment,List.map_append,List.sum_append,List.map_cons,
      List.map_nil,List.sum_cons,List.sum_nil,add_zero,generator,Finsupp.smul_single,
      smul_eq_mul,mul_one,push,h₁]
    rfl

/-- The supremum in diagram_span is an internal direct sum.
An evaluation at any support point annihilates all the other summands. -/
theorem fibres_independent (dp : DualPart) (γ : RootType) :
    iSupIndep (fibreSpan (ordinary γ) (bvCols dp γ)) := by
  intro i
  apply Submodule.disjoint_def.mpr
  intro w hw he
  ext z
  change w z = 0
  by_contra hn
  have ha := fibreSpan_support hw z (Finsupp.mem_support_iff.mpr hn)
  rw [markedFibre_bv] at ha
  let ev : MarkedCycle →ₗ[ℤ] ℤ := FunLike.evalLinearMap ℤ MarkedCycle z
  have hh : (⨆ j, ⨆ _ : j ≠ i, fibreSpan (ordinary γ) (bvCols dp γ) j) ≤
      LinearMap.ker ev := by
    refine iSup_le fun j ↦ iSup_le fun hj ↦ ?_
    intro u hu
    show u z = 0
    by_contra hk
    have hb := fibreSpan_support hu z (Finsupp.mem_support_iff.mpr hk)
    rw [markedFibre_bv] at hb
    exact hj (fibre_unique hb ha)
  exact hn (hh he)

/-- The M exponent as printed in (11.25). -/
def printedM (z : ℤ × ℤ) : ℤ := (z.1-z.2-1)/2

/-- The difference between the two conventions is a single character on
the whole target, even if the input contains several source signatures. -/
theorem correct_M (xs : DualPart) :
    lift RootType.M.cmExponent xs = (linearT 1).comp (lift printedM xs) := by
  apply ext_on_generators
  intro E
  rw [LinearMap.comp_apply,lift_generator,lift_generator,T_generator,push,push]
  have he : RootType.M.cmExponent E.sign = printedM E.sign + 1 := by
    simp only [RootType.cmExponent,ite_true,printedM]
    omega
  rw [he,ILS.charTwistCM_add]

namespace Primitive
variable (h : Primitive x dp γ)

/-- The parameter on the upper left, including both B labels in the M case. -/
def top (t : CMExt (x :: dp) γ) : BDExt dp (decide (γ = .M)) × Fin 2 :=
  (⟨(t.val.1.descended,t.val.2.descend γ),
    cm_bd_param h.orbit h.type t.prop t.val.1.isDescent_descended⟩,t.val.2.epsilon)

theorem top_value (t : CMExt (x :: dp) γ) :
    (h.top t).1.val = (t.val.1.descended,t.val.2.descendCM) ∧
      (h.top t).2 = t.val.2.epsilon := by
  simp only [top,PPSet.descend_symplectic h.type,and_self]

theorem top_injective : Function.Injective h.top := by
  rintro ⟨⟨τ,w⟩,ht⟩ ⟨⟨σ,v⟩,hs⟩ he
  have hd : τ.descended = σ.descended := congrArg (fun a ↦ a.1.val.1) he
  have hw : w.descend γ = v.descend γ := congrArg (fun a ↦ a.1.val.2) he
  have hb : w.epsilon = v.epsilon := congrArg Prod.snd he
  rw [PPSet.descend_symplectic h.type,PPSet.descend_symplectic h.type] at hw
  exact Subtype.ext (Prod.ext (cm_injective h.type (extended_iff.mp ht).1
    (extended_iff.mp hs).1 τ.isDescent_descended (hd.symm ▸ σ.isDescent_descended))
    (PPSet.recover hb hw))

theorem top_surjective : Function.Surjective h.top := by
  rintro ⟨⟨⟨ρ,v⟩,hr⟩,e⟩
  change BDParam dp (decide (γ = .M)) ρ v at hr
  have hl : γ.IsLiftFrom ρ.γ := by
    have ht := hr.type
    rw [← cm_bd_eq h.type] at ht
    rcases h.type with rfl|rfl <;> cases ha : ρ.γ <;>
      simp [RootType.IsLiftFrom,RootType.dualDescent,ha,ordinary] at ht ⊢
  obtain ⟨τ,⟨ht,hu⟩,_⟩ := (prop_11_16 h.orbit h.type hr.special hl).mpr fun he ↦
    (h.strict.ne' he).elim
  have hw : v.prepend e ∈ selections (x :: dp) γ := by
    rw [selection_cm h.orbit h.type (.inl rfl),cm_bd_eq h.type]
    exact ⟨hr.choice,fun _ ↦ h.pair⟩
  refine ⟨⟨(τ,v.prepend e),extended_iff.mpr ⟨ht,hw⟩⟩,Prod.ext (Subtype.ext ?_) ?_⟩
  · change (τ.descended,(v.prepend e).descend γ) = (ρ,v)
    rw [τ.isDescent_descended.unique hu,PPSet.descend_symplectic h.type,PPSet.descend_prepend]
  · exact PPSet.epsilon_prepend _ _

theorem top_bijective : Function.Bijective h.top := ⟨h.top_injective,h.top_surjective⟩

include h

theorem depth {τ : PBP} {w : PPSet} (ht : (τ,w) ∈ extended (x :: dp) γ) :
    τ.depth ≠ 0 := by
  intro he
  have hs := cm_zero_selection h.orbit h.type ((depth_iff h.orbit ht).mp he)
  have hw : ({0} : PPSet) ∈ selections (x :: dp) γ :=
    Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr h.pair)
  simp [hs] at hw

/-- The left vertical map lands in the group on the descended BV shape. -/
theorem bd_fibre (a : BDExt dp (decide (γ = .M)) × Fin 2) :
    bdCycle dp (decide (γ = .M)) a ∈
      fibreSpan (ordinary γ.dualDescent) (bvCols dp γ.dualDescent) a.1.val.1.signature := by
  obtain ⟨⟨⟨ρ,v⟩,hr⟩,e⟩ := a
  change BDParam dp (decide (γ = .M)) ρ v at hr
  have ht := hr.type
  rw [← cm_bd_eq h.type] at ht
  have hi := h.orbit.tail.of_ordinary ht.symm
  apply mem_fibreSpan
  intro z hz
  obtain ⟨r,hr',rfl⟩ := (mem_realize (UnitCoeffs.pre (ρ.cycle_multiplicity v).1 e) z).mp hz
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr'
  have hd := ((cycle_diagram hi hr.mem ha).det hr.orthogonal e).of_ordinary ht
  rw [markedFibre_bv]
  refine ⟨_,hd,?_,?_⟩
  · rw [ILS.innerPreTwist_sign]
    exact (ρ.cycle_valid_sign v a ha).2
  · simp [realize]

/-- (11.29) commutes on the nose as integral cycles. -/
theorem commutes (t : CMExt (x :: dp) γ) :
    theta (x :: dp) γ (bdCycle dp (decide (γ = .M)) (h.top t)) = cmCycle (x :: dp) γ t := by
  rw [h.theta_eq (fibre_le (h.bd_fibre (h.top t)))]
  obtain ⟨⟨τ,w⟩,ht⟩ := t
  change (τ,w) ∈ extended (x :: dp) γ at ht
  have hg := ((mem_extended _ _ _ _).mp ht).2.1
  have hs : (τ.descended.cycle (w.descend γ)).HasSign
      (↑τ.descended.signature.1,↑τ.descended.signature.2) :=
    fun r hr ↦ (τ.descended.cycle_valid_sign _ r hr).2
  change lift γ.cmExponent _ (realize ((τ.descended.cycle (w.descend γ)).pre w.epsilon)) =
    (τ.cycle w).realize
  rw [lift_realize _ _ (hs.pre _)]
  have he := cm_standard (υ := τ) (wp := w) (b := x) (dp := dp) (hg.symm ▸ h.orbit) (hg.symm ▸ ht) (hg.symm ▸ h.type)
    τ.isDescent_descended (h.depth ht) h.strict.ne'
  rw [he,hg]
  rfl

/-- Mixed signatures in (11.24), with support taken after cancellation. -/
theorem theta_descent (hv : v ∈ Submodule.span ℤ (DiagramSet dp γ.dualDescent)) :
    descentSigns (theta (x :: dp) γ v) = signaturesOf v := by
  rw [h.theta_eq hv,descent_lift]

/-- The summand in (11.24) is exactly the corrected fixed-signature
formula of (9.32), including a vacuous summand of the wrong dimension. -/
theorem theta_formula (hv : v ∈ fibreSpan (ordinary γ.dualDescent) (bvCols dp γ.dualDescent) q) :
    theta (x :: dp) γ v =
      formula (ordinary γ) (bvCols (x :: dp) γ) q (target (bvCols (x :: dp) γ)) v := by
  by_cases hn : v = 0
  · rw [hn,map_zero,map_zero]
  obtain ⟨z,hz⟩ := Finsupp.support_nonempty_iff.mpr hn
  obtain ⟨E,_,hs,hq,_⟩ := fibreSpan_support hv z hz
  have hh := (sig_total _).trans (hs.size (bvCols_spec h.orbit.tail).sorted)
  rw [hq,h.columns] at hh
  rw [h.theta_fibre hv,formula_ordinary,ordinaryFormula,hh,Nat.sub_self,ite_eq_left h.type]

end Primitive
/-- In the printed M convention (11.29) acquires T on the right vertical map. -/
theorem printed_square (h : Primitive x dp .M) (t : CMExt (x :: dp) .M) :
    lift printedM (bvCols (x :: dp) .M) (bdCycle dp true (h.top t)) =
      linearT 1 (cmCycle (x :: dp) .M t) := by
  rw [← h.commutes,h.theta_eq (fibre_le (h.bd_fibre (h.top t))),correct_M,LinearMap.comp_apply]
  have ht (w : MarkedCycle) : linearT 1 (linearT 1 w) = w :=
    LinearMap.congr_fun (linearT_squared 1) w
  rw [ht]
  rfl

end BMSZ.Orbit.MYD.FirstPrimitive
