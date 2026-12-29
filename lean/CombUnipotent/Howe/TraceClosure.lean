import CombUnipotent.Howe.TraceVariation

/-! # The closure of a nilpotent conjugacy class -/

noncomputable section
namespace BMSZ.Howe.Scale
open Analysis Analysis.Polar.Lie Analysis.RootDensity ClassicalSpace
open LinearMap Metric NormedSpace
open scoped Classical Matrix.Norms.Operator RealInnerProductSpace

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {R : Signature}
  {G : Type} [Group G] [TopologicalSpace G] (M : C.MatrixModel G)

def realAd (g : G) : real C →ₗ[ℝ] real C where
  toFun := adjointOp M g
  map_add' X Y := by
    apply Subtype.ext
    simp only [adjointOp,Submodule.coe_add,mul_add,add_mul]
  map_smul' c X := by
    apply Subtype.ext
    simp only [adjointOp,Submodule.coe_smul_of_tower,RingHom.id_apply,
      mul_smul_comm,smul_mul_assoc]

omit [FiniteDimensional ℂ V] in
theorem adjoint_mul (g h : G) (X : real C) :
    adjointOp M (g*h) X = adjointOp M g (adjointOp M h X) := by
  apply Subtype.ext
  simp only [adjointOp,map_mul,mul_inv_rev,mul_assoc]

omit [FiniteDimensional ℂ V] in
theorem adjoint_power_zero {X : real C} {n : ℕ} (hx : X.val ^ n = 0) (g : G) :
    (adjointOp M g X).val ^ n = 0 := by
  have h : SemiconjBy (op M g) X.val (adjointOp M g X).val :=
    LinearMap.ext fun x ↦ (adjointOp_apply M g X x).symm
  have e := (h.pow_right n).eq
  rw [← mul_one ((adjointOp M g X).val ^ n),← map_one (op M),
    ← mul_inv_cancel g,map_mul,← mul_assoc,← e,hx,mul_zero,zero_mul]

def realOrbit (X : real C) : Set (real C) := Set.range fun g ↦ adjointOp M g X

variable [TopologicalSpace (real C)] [IsTopologicalAddGroup (real C)]
  [ContinuousSMul ℝ (real C)] [T2Space (real C)]

theorem closure_adjoint {X Y : real C} (h : Y ∈ closure (realOrbit M X)) (g : G) :
    adjointOp M g Y ∈ closure (realOrbit M X) := by
  have hs : Set.MapsTo (realAd M g) (realOrbit M X) (realOrbit M X) := by
    rintro _ ⟨u,rfl⟩
    exact ⟨g*u,adjoint_mul M g u X⟩
  exact hs.closure (realAd M g).continuous_of_finiteDimensional h

theorem closure_nilpotent {X Y : real C} (hn : IsNilpotent X.val)
    (h : Y ∈ closure (realOrbit M X)) : IsNilpotent Y.val := by
  obtain ⟨n,hx⟩ := hn
  let A := (matrices C).toLinearMap.comp (real C).subtype
  have hc : IsClosed {Z : real C | (A Z) ^ n = 0} :=
    isClosed_eq (A.continuous_of_finiteDimensional.pow n) continuous_const
  have hs : realOrbit M X ⊆ {Z : real C | (A Z) ^ n = 0} := by
    rintro _ ⟨g,rfl⟩
    change (matrices C (adjointOp M g X).val) ^ n = 0
    rw [← map_pow,adjoint_power_zero M hx,map_zero]
  refine ⟨n,(matrices C).injective ?_⟩
  rw [map_pow,map_zero]
  exact closure_minimal hs hc h

end BMSZ.Howe.Scale
