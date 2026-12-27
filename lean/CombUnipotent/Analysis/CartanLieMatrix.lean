import CombUnipotent.Analysis.CartanLieClassical

/-! # Inverse differences and conjugation in the real matrix Lie algebra -/

noncomputable section
namespace BMSZ.Analysis.Polar.Lie
open ClassicalSpace RootDensity
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V}

variable {G : Type*} [Group G] [TopologicalSpace G] (M : C.MatrixModel G)

/-- Defining representation in the algebra of complex-linear endomorphisms. -/
def op : G →* Module.End ℂ V where
  toFun g := (M.rep g).val.toLinearMap
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by rw [map_mul]; rfl

theorem op_apply (g : G) (x : V) : op M g x = (M.rep g).val x := rfl

theorem op_injective : Function.Injective (op M) := by
  intro g h he
  exact M.rep.injective (Subtype.ext (LinearEquiv.ext (fun x ↦ DFunLike.congr_fun he x)))

theorem op_pair (g : G) (x y : V) : C.B (op M g x) y = C.B x (op M g⁻¹ y) := by
  have h := (M.rep g).property.1 x (op M g⁻¹ y)
  change C.B (op M g x) (op M g (op M g⁻¹ y)) = _ at h
  rwa [← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one] at h

theorem op_real (g : G) : C.IsReal (op M g) := (M.rep g).property.2

theorem difference (g : G) : op M g - op M g⁻¹ ∈ real C := by
  constructor
  · intro x y
    simp only [LinearMap.sub_apply,map_sub,LinearMap.sub_apply,op_pair M g,op_pair M g⁻¹,inv_inv]
    abel
  · intro x
    rw [LinearMap.sub_apply,map_sub,op_real M g x,op_real M g⁻¹ x,LinearMap.sub_apply]

theorem compact_difference (k : M.compact) :
    C.theta (op M k - op M (k:G)⁻¹) = op M k - op M (k:G)⁻¹ := by
  have h (u : M.compact) : C.theta (op M u) = op M u :=
    (theta_eq _).mpr ((M.mem_compact u).mp u.property).2
  rw [map_sub,h k,← Subgroup.coe_inv,h k⁻¹]

theorem conjugate (g : G) {A : Module.End ℂ V} (ha : A ∈ real C) :
    op M g⁻¹ * A * op M g ∈ real C := by
  constructor
  · intro x y
    rw [mul_apply_eq_comp,mul_apply_eq_comp,op_pair,inv_inv,mul_apply_eq_comp,
      mul_apply_eq_comp,← op_pair M g x]
    exact ha.1 _ _
  · intro x
    rw [mul_apply_eq_comp,mul_apply_eq_comp,op_real M g⁻¹ _,ha.2 _,op_real M g x,
      mul_apply_eq_comp,mul_apply_eq_comp]

variable [FiniteDimensional ℂ V]

abbrev Mat (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] :=
  Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ

def matrices (C : ClassicalSpace V) : Module.End ℂ V ≃ₐ[ℝ] Mat V :=
  (LinearMap.toMatrixAlgEquiv C.polarBasis).restrictScalars ℝ

def mat : G →* Mat V := (matrices C).toMonoidHom.comp (op M)

theorem mat_cont (hn : M.Native) : Continuous (mat M) := hn.continuous

theorem mat_injective : Function.Injective (mat M) :=
  (matrices C).injective.comp (op_injective M)

open scoped Matrix.Norms.Operator in
theorem exp_mem {A : Module.End ℂ V} (ha : A ∈ real C) (ht : C.theta A = A) :
    ∃ k : M.compact, mat M k = NormedSpace.exp (matrices C A) := by
  let g := M.rep.symm ⟨exEquiv (matrices C) A,ex_real (matrices C) ha⟩
  have hg : g ∈ M.compact := by
    rw [M.mem_compact,show M.rep g = _ from M.rep.apply_symm_apply _]
    exact ex_compact (matrices C) ha ht
  refine ⟨⟨g,hg⟩,?_⟩
  change matrices C ((M.rep g).val.toLinearMap) = _
  rw [show M.rep g = _ from M.rep.apply_symm_apply _]
  exact ex_map (matrices C) A

end BMSZ.Analysis.Polar.Lie
