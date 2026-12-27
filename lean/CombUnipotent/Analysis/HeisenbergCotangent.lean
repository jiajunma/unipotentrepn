import CombUnipotent.Analysis.HeisenbergChart
import CombUnipotent.Analysis.HeisenbergFourier
import CombUnipotent.Analysis.PrincipalWittStrong

/-! # Linear changes of variables preserving a polarization -/

noncomputable section
namespace BMSZ.Analysis.Heisenberg
open Real MeasureTheory

variable {l : ℕ}

/-- A volume-preserving transformation and its inverse transpose. -/
structure Cotangent (l : ℕ) where
  base : Coord l ≃L[ℝ] Coord l
  fiber : Coord l ≃L[ℝ] Coord l
  adj : ∀ p q, dot (fiber p) (base q) = dot p q
  volume_base : MeasurePreserving base

namespace Cotangent
variable (A : Cotangent l)

def sym : Point l ≃* Point l where
  toFun a := ⟨A.base a.q,A.fiber a.p,a.z⟩
  invFun a := ⟨A.base.symm a.q,A.fiber.symm a.p,a.z⟩
  left_inv a := by simp
  right_inv a := by simp
  map_mul' a b := by simp only [Point.mul_def,A.adj,map_add]

def op : Model l ≃L[ℂ] Model l :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A.base.symm)
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A.base)
    (by
      ext1 u
      ext x
      change u (A.base (A.base.symm x)) = u x
      rw [ContinuousLinearEquiv.apply_symm_apply])
    (by
      ext1 u
      ext x
      change u (A.base.symm (A.base x)) = u x
      rw [ContinuousLinearEquiv.symm_apply_apply])

theorem op_apply (u : Model l) (x : Coord l) : A.op u x = u (A.base.symm x) := rfl

theorem iso (u v : Model l) : pairing (A.op u) (A.op v) = pairing u v := by
  unfold pairing
  rw [← A.volume_base.integral_comp A.base.toHomeomorph.measurableEmbedding]
  simp only [A.op_apply,ContinuousLinearEquiv.symm_apply_apply]

theorem cov (a : Point l) (u : Model l) : A.op (rho a u) = rho (A.sym a) (A.op u) := by
  ext x
  obtain ⟨y,rfl⟩ := A.base.surjective x
  rw [op_apply,rho_apply,rho_apply,op_apply]
  simp only [sym,MulEquiv.coe_mk,Equiv.coe_fn_mk,phase,A.adj,
    map_add,map_smul,ContinuousLinearEquiv.symm_apply_apply]

def lift : Implementer l := ⟨A.op,A.sym,A.iso,A.cov⟩

theorem lift_op : A.lift.op = A.op := rfl

theorem lift_sym (a : Point l) : A.lift.sym a = ⟨A.base a.q,A.fiber a.p,a.z⟩ := rfl

theorem lift_fixed (h : A.fiber = A.base) : A.lift.op (Vacuum.vector l) = Vacuum.vector l := by
  ext x
  obtain ⟨y,rfl⟩ := A.base.surjective x
  have hd := A.adj y y
  rw [h] at hd
  have he : Vacuum.exponent (A.base y) = Vacuum.exponent y := by
    simpa only [Vacuum.exponent,pow_two,dot] using congrArg (fun a : ℝ ↦ -a/2) hd
  simp only [lift_op,op_apply,ContinuousLinearEquiv.symm_apply_apply,Vacuum.vector_apply,he]

theorem lift_unitary (h : A.fiber = A.base) : A.lift.UnitaryFrame := by
  intro v
  obtain ⟨y,rfl⟩ := A.base.surjective v
  refine ⟨y,0,fun t ↦ ?_,fun t ↦ ?_⟩ <;> simp [A.lift_sym,rayPoint,qline,pline,h]

theorem strong {T : Type*} [TopologicalSpace T] (f : T → Cotangent l)
    (h : ∀ x, Continuous fun t ↦ (f t).base x)
    (hi : ∀ x, Continuous fun t ↦ (f t).base.symm x) (u : Model l) :
    Continuous fun t ↦ (f t).lift.op u :=
  Principal.Model.QMat.Pullback.strong_of_pointwise (fun t ↦ (f t).base.symm) u hi h

end Cotangent

end BMSZ.Analysis.Heisenberg
