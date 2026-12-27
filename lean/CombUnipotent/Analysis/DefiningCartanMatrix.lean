import CombUnipotent.Analysis.DefiningCartanGram
import Mathlib.Topology.Instances.Matrix

/-! # Matrix topology and the Frobenius trace in the defining representation -/

noncomputable section
namespace BMSZ.ClassicalSpace
open Analysis
open scoped ComplexConjugate Matrix

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {G : Type*} [Group G] [TopologicalSpace G] (C : ClassicalSpace V)

/-- Coordinates for the positive form on the defining space. -/
def polarBasis : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V := by
  let _ : NormedAddCommGroup V := C.polarInner.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ V := InnerProductSpace.ofCore C.polarInner.toCore
  exact (stdOrthonormalBasis ℂ V).toBasis

theorem polarBasis_repr (x : V) (i : Fin (Module.finrank ℂ V)) :
    C.polarBasis.repr x i = C.h x (C.polarBasis i) := by
  let _ : NormedAddCommGroup V := C.polarInner.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ V := InnerProductSpace.ofCore C.polarInner.toCore
  let b := stdOrthonormalBasis ℂ V
  exact (b.coe_toBasis_repr_apply x i).trans (b.repr_apply_apply x i)

theorem h_sum (x y : V) :
    C.h x y = ∑ i, conj (C.polarBasis.repr y i) * C.polarBasis.repr x i := by
  conv_lhs => rw [← C.polarBasis.sum_repr y]
  simp only [h,map_sum,map_smulₛₗ,RingHom.id_apply,smul_eq_mul,C.polarBasis_repr]

namespace MatrixModel
variable {C} (M : C.MatrixModel G)

def matrix (g : G) :
    Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ :=
  LinearMap.toMatrix C.polarBasis C.polarBasis (M.rep g).val.toLinearMap

/-- The only additional topological hypothesis for properness. -/
def Native : Prop := Topology.IsInducing M.matrix

theorem matrix_injective : Function.Injective M.matrix := by
  intro g h he
  exact M.rep.injective (Subtype.ext (LinearEquiv.toLinearMap_injective
    ((LinearMap.toMatrix C.polarBasis C.polarBasis).injective he)))

theorem gram_matrix (g : G) :
    LinearMap.toMatrix C.polarBasis C.polarBasis
      (C.polarGram (M.rep g)).val.toLinearMap = (M.matrix g)ᴴ * M.matrix g := by
  ext i j
  rw [LinearMap.toMatrix_apply, LinearEquiv.coe_toLinearMap, C.polarBasis_repr,
    C.polarGram_h, C.h_sum, Matrix.mul_apply]
  simp only [matrix,Matrix.conjTranspose_apply, LinearMap.toMatrix_apply,
    LinearEquiv.coe_toLinearMap, starRingEnd_apply]

theorem trace_moments (R : RootDensity.Signature) (hf : R.Fits C) (g : G) (k : ℕ) :
    (Matrix.trace (((M.matrix g)ᴴ * M.matrix g) ^ k)).re =
      Weights.moments R.copies R.zeroWeights (M.coord R hf g) k := by
  rw [← (M.coord_singular R hf g).moments, LinearMap.trace_eq_matrix_trace ℂ C.polarBasis]
  congr 2
  rw [← M.gram_matrix]
  exact (map_pow (LinearMap.toMatrixAlgEquiv C.polarBasis) _ k).symm

theorem frobenius (R : RootDensity.Signature) (hf : R.Fits C) (g : G) :
    ∑ j, ∑ i, ‖M.matrix g i j‖ ^ 2 =
      Weights.moments R.copies R.zeroWeights (M.coord R hf g) 1 := by
  rw [← M.trace_moments, pow_one]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

variable {M}

theorem Native.continuous_coord (h : M.Native) (R : RootDensity.Signature) (hf : R.Fits C) :
    Continuous (M.coord R hf) := by
  apply Weights.continuous_of_moments (c := R.copies) (z := R.zeroWeights)
    (by rcases R.copies_cases with h'|h' <;> omega)
    (fun g ↦ (M.coord_ordered R hf g).1) (fun g ↦ (M.coord_ordered R hf g).2)
  have hm : Continuous M.matrix := h.continuous
  apply continuous_pi
  intro k
  simp_rw [← M.trace_moments R hf]
  fun_prop

end MatrixModel
end BMSZ.ClassicalSpace
