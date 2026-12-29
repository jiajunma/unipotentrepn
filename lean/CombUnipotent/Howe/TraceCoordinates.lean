import CombUnipotent.Analysis.ThetaTraceTensor

/-!
# Trace coordinates on the real Lie algebra

Use the real trace pairing with the normalization of the Cartan
decomposition. An arbitrary ordered basis and its trace dual can
be used for the differential operators.
-/

noncomputable section
namespace BMSZ.Howe.Scale
open Analysis Analysis.Polar.Lie Analysis.RootDensity ClassicalSpace
open LinearMap Finset
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {R : Signature} {ι : Type} [Fintype ι]

def traceForm (C : ClassicalSpace V) (R : Signature) : LinearMap.BilinForm ℝ (real C) :=
  LinearMap.mk₂ ℝ (tracePair R)
    (fun X Y Z ↦ by simp [tracePair,add_mul,add_div,add_comm])
    (fun t X Y ↦ by
      simp only [tracePair,Submodule.coe_smul_of_tower,smul_mul_assoc,
        LinearMap.map_smul_of_tower,Complex.real_smul,Complex.re_ofReal_mul,smul_eq_mul]
      ring)
    (fun X Y Z ↦ by simp [tracePair,mul_add,add_div,add_comm])
    (fun t X Y ↦ by
      simp only [tracePair,Submodule.coe_smul_of_tower,mul_smul_comm,
        LinearMap.map_smul_of_tower,Complex.real_smul,Complex.re_ofReal_mul,smul_eq_mul]
      ring)

theorem traceForm_injective (C : ClassicalSpace V) (R : Signature) :
    Function.Injective (traceForm C R) := by
  obtain ⟨A⟩ := CartanAxes.exists_axes C R
  intro X Y h
  refine (A.backward X).symm.trans (Eq.trans ?_ (A.backward Y))
  apply sum_congr rfl
  intro i _
  rw [tracePair_symm _ X, tracePair_symm _ Y]
  exact congrArg (fun r : ℝ ↦ r • A.dualAxis i) (DFunLike.congr_fun h (A.axis i))

def traceEquiv (C : ClassicalSpace V) (R : Signature) :
    real C ≃ₗ[ℝ] Module.Dual ℝ (real C) :=
  LinearEquiv.ofBijective (traceForm C R) ⟨traceForm_injective C R,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (show Module.finrank ℝ (real C) = Module.finrank ℝ (Module.Dual ℝ (real C)) by
        simp)).mp (traceForm_injective C R)⟩

variable (R) (a : Module.Basis ι ℝ (real C))

def dualAxis (i : ι) : real C := (traceEquiv C R).symm (a.coord i)

omit [Fintype ι] in
theorem dual_apply (i : ι) (X : real C) :
    tracePair R (dualAxis R a i) X = a.repr X i :=
  DFunLike.congr_fun ((traceEquiv C R).apply_symm_apply (a.coord i)) X

theorem basis_forward (X : real C) :
    ∑ i, tracePair R (dualAxis R a i) X • a i = X := by
  simp only [dual_apply,a.sum_repr]

theorem basis_backward (X : real C) :
    ∑ i, tracePair R (a i) X • dualAxis R a i = X := by
  apply traceForm_injective C R
  apply a.ext
  intro j
  rw [map_sum,LinearMap.sum_apply]
  have eval (i : ι) : traceForm C R (dualAxis R a i) (a j) = if i = j then 1 else 0 := by
    change tracePair R _ _ = _
    rw [dual_apply]
    simp [Finsupp.single_apply]
  rw [sum_eq_single j]
  · rw [map_smul,LinearMap.smul_apply,eval,ite_eq_left rfl,smul_eq_mul,mul_one]
    exact tracePair_symm _ _
  · intro i _ h
    rw [map_smul,LinearMap.smul_apply,eval,ite_eq_right h,smul_zero]
  simp

variable {R} {G : Type} [Group G] [TopologicalSpace G]
  (M : C.MatrixModel G) (g : G)

theorem basis_transfer (R : Signature) {E : Type} [AddCommGroup E] [Module ℝ E]
    (F : real C →ₗ[ℝ] real C →ₗ[ℝ] E) :
    ∑ i, F (adjointOp M g (a i)) (dualAxis R a i) =
      ∑ i, F (a i) (adjointOp M g⁻¹ (dualAxis R a i)) :=
  transfer_sum (R := R) M a (dualAxis R a) g
    (fun _ ↦ basis_forward R a _) (fun _ ↦ basis_backward R a _) F

end BMSZ.Howe.Scale
