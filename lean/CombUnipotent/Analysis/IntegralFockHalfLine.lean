import CombUnipotent.Analysis.IntegralFockHalfJacobi
import CombUnipotent.Analysis.IntegralFockNormalize

/-! # The half-determinant identity along a noncompact one-parameter subgroup -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock.Schrodinger.Half
open Module Symplectic OrthogonalSum Heisenberg Quantization

variable {l : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
  {C : ClassicalSpace E} (D : Adapted C l)
  (hd : C.d = -1) (he : C.ε = -1)
  (g : C.realGroup) (U : Implementer l)
  (hu : ∀ x z, U.sym (Symplectic.point x z) = Symplectic.point (D.act g x) z)
  (P : Line D) (hl : ∀ t s, P.phase (t+s) = P.phase t * P.phase s)
  (hp : P.Derives (Vacuum.vector l))

include hd he hu hp in
theorem first_variation (t : ℝ) :
    HasDerivAt (fun u ↦ ((P.move u).trans U).value)
      (-(LinearMap.trace ℂ E (read (g * P.phase t) * P.Z) / 2) * ((P.move t).trans U).value) t := by
  have hv (x z) : ((P.move t).trans U).sym (Symplectic.point x z) =
      Symplectic.point (D.act (g * P.phase t) x) z := by
    change U.sym ((P.move t).sym _) = _
    rw [P.cover,hu,D.act_mul]
  rw [← trace D hd he _ _ hv]
  have h (u : Model l) : Heisenberg.pairing (U.op u) (Vacuum.vector l) =
      Heisenberg.pairing u (U.op.symm (Vacuum.vector l)) := by
    rw [← U.iso u,U.op.apply_symm_apply]
  change HasDerivAt (fun u ↦ Heisenberg.pairing (U.op ((P.move u).op _)) _)
    (Heisenberg.pairing (U.op ((P.move t).op _)) _) t
  simp only [h]
  exact P.orbit_derivative hp _ t

omit [FiniteDimensional ℂ E] in
include hl in
theorem matrix_variation (t : ℝ) (x : E) (φ : Module.Dual ℂ E) :
    HasDerivAt (fun u ↦ φ ((g * P.phase u).val x)) (φ ((g * P.phase t).val (P.Z x))) t := by
  have h : HasDerivAt (fun u ↦ φ ((g * P.phase (t + u)).val x))
      (φ ((g * P.phase t).val (P.Z x))) (t-t) := by
    simp only [sub_self,hl,← mul_assoc]
    exact P.diff x (φ.comp (g * P.phase t).val.toLinearMap)
  simpa only [add_sub_cancel] using h.comp_sub_const t t

include hd he hu hl hp in
theorem constant (u : ℝ) :
    ((P.move u).trans U).value ^ 2 * LinearMap.det (block (g * P.phase u)) =
      U.value ^ 2 * LinearMap.det (block g) := by
  let f (x) := ((P.move x).trans U).value ^ 2 * LinearMap.det (block (g * P.phase x))
  have h (t) : HasDerivAt f 0 t := by
    have hv := first_variation D hd he g U hu P hp t
    have hm := jacobi (fun x ↦ g * P.phase x) t P.Z (matrix_variation D g P hl t)
    convert (hv.fun_pow 2).fun_mul hm using 1
    norm_num
    ring
  have e := is_const_of_deriv_eq_zero (fun t ↦ (h t).differentiableAt)
    (fun t ↦ (h t).deriv) u 0
  have h₀ : ((P.move 0).trans U).value = U.value := by
    change Heisenberg.pairing (U.op ((P.move 0).op _)) _ = _
    rw [P.one]
    rfl
  simpa only [f,h₀,P.zero,mul_one] using e

end BMSZ.Analysis.SectionTen.Moment.Fock.Schrodinger.Half
