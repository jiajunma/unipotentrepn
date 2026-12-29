import CombUnipotent.Analysis.ThetaCartanAxes

/-! # Moving conjugation across the trace tensor -/

noncomputable section
namespace BMSZ.Analysis.Polar.Lie

open ClassicalSpace RootDensity LinearMap Finset
open scoped Classical ComplexConjugate

variable {V : Type} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {R : Signature}

variable {G E : Type} [Group G] [TopologicalSpace G] (M : C.MatrixModel G)
  [AddCommGroup E] [Module ℝ E]

def adjointOp (g : G) (x : real C) : real C :=
  ⟨op M g * x.val * op M g⁻¹,by simpa only [inv_inv] using conjugate M g⁻¹ x.prop⟩

theorem adjointOp_apply (g : G) (x : real C) (v : V) :
    (adjointOp M g x).val (op M g v) = op M g (x.val v) := by
  change ((op M g * x.val * op M g⁻¹) * op M g) v = _
  rw [mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_one]
  rfl

theorem adjointOp_compact (k : M.compact) (x : real C) (hx : C.theta x.val = x.val) :
    C.theta (adjointOp M k.val x).val = (adjointOp M k.val x).val := by
  have h (u : M.compact) : C.theta (op M u) = op M u :=
    (theta_eq _).mpr ((M.mem_compact u).mp u.property).2
  simp only [adjointOp,C.theta_mul,h k,hx,← Subgroup.coe_inv,h k⁻¹]

theorem trace_adjoint (g : G) (x y : real C) :
    tracePair R x (adjointOp M g y) = tracePair R y (adjointOp M g⁻¹ x) := by
  simp only [tracePair,adjointOp,inv_inv]
  rw [← mul_assoc,← mul_assoc,trace_mul_comm,← mul_assoc,← mul_assoc,trace_mul_comm]

theorem transfer_sum {I : Type} [Fintype I] (a b : I → real C) (g : G)
    (ha : ∀ i, ∑ j, tracePair R (b j) (adjointOp M g (a i)) • a j = adjointOp M g (a i))
    (hb : ∀ j, ∑ i, tracePair R (a i) (adjointOp M g⁻¹ (b j)) • b i = adjointOp M g⁻¹ (b j))
    (F : real C →ₗ[ℝ] real C →ₗ[ℝ] E) :
    ∑ i, F (adjointOp M g (a i)) (b i) = ∑ j, F (a j) (adjointOp M g⁻¹ (b j)) := by
  calc
    _ = ∑ i, ∑ j, tracePair R (b j) (adjointOp M g (a i)) • F (a j) (b i) := by
      apply sum_congr rfl
      intro i _
      conv_lhs => rw [← ha i]
      simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      conv_rhs => rw [← hb j]
      simp only [map_sum,map_smul,trace_adjoint M g]

namespace CartanAxes

variable (d : CartanAxes C R)

theorem transfer_compact (k : M.compact) (F : real C →ₗ[ℝ] real C →ₗ[ℝ] E) :
    ∑ i, F (adjointOp M k.val (d.a i)) (d.a i) =
      ∑ i, F (d.a i) (adjointOp M k.val⁻¹ (d.a i)) :=
  transfer_sum (R := R) M d.a d.a k.val
    (fun i ↦ d.expansion _ (adjointOp_compact M k _ (d.fixed i)))
    (fun i ↦ d.expansion _ (adjointOp_compact M k⁻¹ _ (d.fixed i))) F

theorem transfer (g : G) (F : real C →ₗ[ℝ] real C →ₗ[ℝ] E) :
    (∑ i, F (adjointOp M g (d.a i)) (d.a i)) -
      (∑ j, F (adjointOp M g (d.p j)) (d.p j)) =
    (∑ i, F (d.a i) (adjointOp M g⁻¹ (d.a i))) -
      (∑ j, F (d.p j) (adjointOp M g⁻¹ (d.p j))) := by
  have e (x : real C) : adjointOp M g⁻¹ (-x) = -adjointOp M g⁻¹ x := by
    apply Subtype.ext
    simp [adjointOp]
  have h := transfer_sum (R := R) M d.axis d.dualAxis g
    (fun _ ↦ d.forward _) (fun _ ↦ d.backward _) F
  simpa only [Fintype.sum_sum_type,axis,dualAxis,Sum.elim_inl,Sum.elim_inr,e,map_neg,
    sum_neg_distrib,sub_eq_add_neg] using h

end CartanAxes
end BMSZ.Analysis.Polar.Lie
