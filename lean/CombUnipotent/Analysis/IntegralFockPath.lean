import CombUnipotent.Analysis.IntegralFockAdjoint

/-! # The first variation of Heisenberg covariance -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock.Schrodinger
open Module Finset Symplectic Heisenberg Real
open scoped Classical InnerProductSpace
open Complex (I)

variable {l : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E] {C : ClassicalSpace E}

open Filter Topology
variable [FiniteDimensional ℂ E] {D : Adapted C l}

structure Line (D : Adapted C l) where
  move : ℝ → Implementer l
  one : ∀ u, (move 0).op u = u
  add : ∀ t s u, (move (t+s)).op u = (move t).op ((move s).op u)
  strong : ∀ u, Continuous fun t ↦ (move t).op u
  phase : ℝ → C.realGroup
  zero : phase 0 = 1
  cover : ∀ t x z, (move t).sym (Symplectic.point x z) =
    Symplectic.point (D.act (phase t) x) z
  Z : Module.End ℂ E
  lie : Z ∈ C.g
  diff : ∀ x (L : Module.Dual ℂ E),
    HasDerivAt (fun t ↦ L ((phase t).val x)) (L (Z x)) 0

namespace Line

variable (P : Line D)

omit [FiniteDimensional ℂ E] in
theorem shift (x : E) (u : Model l) (t : ℝ) :
    (P.move t).op (op D x u) = op D x ((P.move t).op u) +
      op D ((P.phase t).val x - x) ((P.move t).op u) := by
  rw [map_sub,LinearMap.sub_apply,add_sub_cancel]
  exact DFunLike.congr_fun (covariance D (P.phase t) _ (P.cover t) x) u

private theorem vanish {f : ℝ → ℂ} {b : ℂ} (h : HasDerivAt f b 0)
    (hf : f 0 = 0) (g : ℝ → ℂ) (hg : Continuous g) :
    HasDerivAt (fun t ↦ f t * g t) (b * g 0) 0 := by
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  simpa only [zero_add,hf,zero_mul,sub_zero,smul_mul_assoc] using
    h.tendsto_slope_zero.mul (hg.continuousWithinAt (s := {0}ᶜ) (x := 0))

theorem variation (x : E) (u : Model l) (L : Model l →L[ℂ] ℂ) :
    HasDerivAt (fun t ↦ L (op D ((P.phase t).val x - x) ((P.move t).op u)))
      (L (op D (P.Z x) u)) 0 := by
  let B := Quantization.base E
  have h (i) := vanish ((P.diff x (B.coord i)).sub_const (B.coord i x))
    (by rw [P.zero]; exact sub_self _) (fun t ↦ L (op D (B i) ((P.move t).op u)))
    (L.continuous.comp ((op_continuous D (B i)).comp (P.strong u)))
  have e (y : E) (v : Model l) :
      L (op D y v) = ∑ i, B.coord i y * L (op D (B i) v) := by
    conv_lhs => rw [← B.sum_repr y]
    simp only [Basis.coord_apply,map_sum,map_smul,LinearMap.sum_apply,
      LinearMap.smul_apply,smul_eq_mul]
  simp only [e (_ - x),e (P.Z x)]
  simp only [map_sub]
  simpa only [P.one] using HasDerivAt.fun_sum (u := univ) (fun i _ ↦ h i)

def Derives (u : Model l) : Prop :=
  ∀ v : Model l, HasDerivAt (fun t ↦ Heisenberg.pairing ((P.move t).op u) v)
    (Heisenberg.pairing (quad D P.Z u) v) 0

variable (hd : C.d = -1) (hs : C.ε = -1)

include hd hs in
theorem translate (x : E) (u : Model l) (hu : P.Derives u) : P.Derives (op D x u) := by
  intro v
  have hv := P.variation x u (pairCLM v)
  simp only [pairCLM_apply] at hv
  have he (w : Model l) : Heisenberg.pairing (op D x w) v =
      -Heisenberg.pairing w (op D (C.J x) v) := by
    rw [adjoint,C.J_sq,hs,hd,neg_one_mul,neg_neg,neg_neg,one_smul]
  have hk := (hu (op D (C.J x) v)).neg.add hv
  simp only [Pi.add_def,Pi.neg_def,← he] at hk
  rw [eq_add_of_sub_eq (quad_bracket D hd hs P.lie x u),add_comm]
  simp only [P.shift,pairing_wave,map_add,inner_add_right]
  simpa only [pairing_wave] using hk

include hd hs in
theorem dual_vacuum {x : E} (hx : op D (C.J x) (Vacuum.vector l) = 0)
    (v : Model l) :
    HasDerivAt (fun t ↦ Heisenberg.pairing ((P.move t).op (Vacuum.vector l)) (op D x v))
      (Heisenberg.pairing (quad D P.Z (Vacuum.vector l)) (op D x v)) 0 := by
  have he (t : ℝ) := P.shift (C.J x) (Vacuum.vector l) t
  simp only [hx,map_zero] at he
  have hq := quad_bracket D hd hs P.lie (C.J x) (Vacuum.vector l)
  rw [hx,map_zero,zero_sub] at hq
  have h := P.variation (C.J x) (Vacuum.vector l) (pairCLM v)
  simp only [pairCLM_apply,← hq,fun t ↦ (neg_eq_of_add_eq_zero_right (he t).symm).symm] at h
  simp only [adjoint]
  simpa only [pairing_wave,map_neg,inner_neg_right] using h

end Line
end BMSZ.Analysis.SectionTen.Moment.Fock.Schrodinger
