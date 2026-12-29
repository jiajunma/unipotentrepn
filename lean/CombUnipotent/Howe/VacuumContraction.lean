import CombUnipotent.Howe.PolynomialBracket
import Mathlib.LinearAlgebra.Projection

/-!
# The vacuum of an algebraic quadratic operator

For a polarization into two Lagrangians the projection onto either
summand is adjoint to the complementary projection. In the quadratic
sum the second summand can therefore be moved next to the vacuum,
where it vanishes. The other summand reduces to a trace by the CCR.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock.Quantization
open Module Finset LinearMap
open Complex (I)
open scoped Classical

variable {E M : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
  [AddCommGroup M] [Module ℂ M] {C : ClassicalSpace E} {U V : Submodule ℂ E}
  {ρ : E →ₗ[ℂ] Module.End ℂ M} {S : Module.End ℂ E}

omit [FiniteDimensional ℂ E] in
theorem projection_adjoint (h : IsCompl U V)
    (hu : ∀ x ∈ U, ∀ y ∈ U, C.B x y = 0)
    (hv : ∀ x ∈ V, ∀ y ∈ V, C.B x y = 0) (x y : E) :
    C.B (U.projection V h x) y = C.B x ((1 - U.projection V h : Module.End ℂ E) y) := by
  have hx := Submodule.projection_apply_mem h x
  have hy := Submodule.projection_apply_mem h y
  have a := hv _ (Submodule.sub_projection_mem h x) _ (Submodule.sub_projection_mem h y)
  rw [map_sub C.B,LinearMap.sub_apply,map_sub (C.B (U.projection V h x)),hu _ hx _ hy,sub_zero] at a
  rw [LinearMap.sub_apply,one_apply_eq_self]
  exact (sub_eq_zero.mp a).symm

theorem trace_project (h : IsCompl U V) (hs : ∀ x ∈ U, S x ∈ U) :
    trace ℂ E (S * U.projection V h) = trace ℂ U (S.restrict hs) := by
  have he : (U.projectionOnto V h).comp (S.comp U.subtype) = S.restrict hs := by
    ext x
    exact congrArg Subtype.val (Submodule.projectionOnto_apply_left h ⟨S x,hs _ x.prop⟩)
  rw [← he,LinearMap.trace_comp_comm']
  rfl

theorem mate_trace (he : C.ε = -1) (T : Module.End ℂ E) :
    ∑ i, C.B (T (base E i)) (mate C i) = -trace ℂ E T := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (base E),Matrix.trace]
  simp only [C.B_swap (mate C _),he,neg_one_mul,extract,Matrix.diag_apply,
    LinearMap.toMatrix_apply,Finset.sum_neg_distrib]

theorem CCR.vacuum (hr : CCR C ρ) (he : C.ε = -1) (h : IsCompl U V)
    (hu : ∀ x ∈ U, ∀ y ∈ U, C.B x y = 0)
    (hv : ∀ x ∈ V, ∀ y ∈ V, C.B x y = 0) (hs : ∀ x ∈ U, S x ∈ U)
    {v : M} (hz : ∀ x ∈ U, ρ x v = 0) :
    quantize C ρ S v = -(trace ℂ U (S.restrict hs) / 2) • v := by
  let P := U.projection V h
  have hc := DFunLike.congr_fun (contraction C (block ρ S) (1-P) P
    (projection_adjoint h hu hv)) v
  simp only [LinearMap.sum_apply] at hc
  have hb (x y : E) : block ρ S x (P y) v = 0 := by
    rw [block_apply,mul_apply_eq_comp,hz _ (Submodule.projection_apply_mem h y),map_zero]
  simp only [hb,sum_const_zero] at hc
  have ha (x y : E) :
      block ρ S x y v = (2*I*C.B ((S*P) x) y) • v + block ρ S ((1-P) x) y v := by
    have ht := DFunLike.congr_fun (hr (S (P x)) y) v
    rw [LinearMap.sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,
      hz _ (hs _ (Submodule.projection_apply_mem h x)),map_zero,sub_zero,LinearMap.smul_apply,
      one_apply_eq_self] at ht
    rw [LinearMap.sub_apply,one_apply_eq_self,map_sub,LinearMap.sub_apply,
      LinearMap.sub_apply,mul_apply_eq_comp,← ht]
    change _ = block ρ S (P x) y v + (_ - block ρ S (P x) y v)
    abel
  rw [quantize,LinearMap.smul_apply,LinearMap.sum_apply]
  rw [Finset.sum_congr rfl (fun i _ ↦ ha (base E i) (mate C i))]
  rw [sum_add_distrib,hc,add_zero,← sum_smul,← mul_sum,mate_trace he,trace_project h hs,
    smul_smul]
  congr 1
  field_simp
  ring

end BMSZ.Analysis.SectionTen.Moment.Fock.Quantization
