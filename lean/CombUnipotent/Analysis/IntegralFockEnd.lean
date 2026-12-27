import CombUnipotent.Analysis.IntegralFockDense
import CombUnipotent.Analysis.IntegralMomentMinor

/-! # Linear and polynomial tests on the compact form -/

noncomputable section
namespace BMSZ.ClassicalSpace
open Module Analysis.SectionTen.Moment MvPolynomial

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {p : ℂ → V ≃ₗ[ℂ] V} (hp : C.CompactCurve p)
include hp

theorem CompactCurve.inverse : C.CompactCurve (fun z ↦ (p z)⁻¹) := by
  refine ⟨fun z ↦ C.complexK.inv_mem (hp.complex z),
    fun t ↦ C.compactGroup.inv_mem (hp.real t),?_⟩
  intro x φ
  let y := (C.B.toDual C.nondegenerate).symm φ
  have he (z : ℂ) : φ ((p z)⁻¹ x) = C.B.flip x (p z y) := by
    change φ ((p z).symm x) = C.B (p z y) x
    rw [← LinearMap.BilinForm.apply_toDual_symm_apply (B := C.B) (hB := C.nondegenerate) φ,
      ← (hp.complex z).1 y,LinearEquiv.apply_symm_apply]
  simp only [he]
  exact hp.diff y (C.B.flip x)

theorem CompactCurve.diff_end (φ : Module.Dual ℂ (Module.End ℂ V)) :
    Differentiable ℂ fun z ↦ φ (p z).toLinearMap := by
  let b := finBasis ℂ V
  have he (z : ℂ) : (p z).toLinearMap = ∑ i, LinearMap.smulRightₗ (b.coord i) (p z (b i)) := by
    ext x
    rw [LinearMap.sum_apply]
    change p z x = ∑ i, b.repr x i • p z (b i)
    simp only [← map_smul,← map_sum,b.sum_repr]
  simp only [he,map_sum]
  exact Differentiable.fun_sum fun i _ ↦ hp.diff (b i) (φ.comp (LinearMap.smulRightₗ (b.coord i)))

theorem CompactCurve.diff_poly (r : Poly V) : Differentiable ℂ fun z ↦ ev (p z).toLinearMap r := by
  induction r using MvPolynomial.induction_on with
  | C c => simp only [ev,eval_C]; exact differentiable_const _
  | add r s hr hs => simp only [map_add]; exact hr.add hs
  | mul_X r i hr =>
    simp only [map_mul,ev,eval_X]
    exact hr.mul (hp.diff_end i)

omit hp
variable (C)

theorem compact_poly (r : Poly V) (h : ∀ k ∈ C.compactGroup, ev k.toLinearMap r = 0) :
    ∀ g ∈ C.complexK, ev g.toLinearMap r = 0 :=
  C.compact_dense (f := fun g ↦ ev g.toLinearMap r) (fun _ hp ↦ hp.diff_poly r) h

end BMSZ.ClassicalSpace
