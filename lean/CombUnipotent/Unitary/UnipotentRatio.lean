import CombUnipotent.Unitary.HermitianRatio
import CombUnipotent.Orbit.PrimitiveKernel

/-! # The comparison acts as the identity on each primitive quotient -/

noncomputable section

namespace BMSZ.TypeA.Induction
open BMSZ.Orbit BMSZ.Orbit.SYD Module LinearMap
open scoped ComplexConjugate

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {Q : Hermitian V} {R : Hermitian W} {T : Module.End ℂ V} {N : Module.End ℂ W}

namespace Isometry
open Hermitian
open Jordan HalfFlag
variable {n m : ℕ} {f : V ≃ₗ[ℂ] W} {L : Module.End ℂ V}
variable (X : Adjoint Q T) (Y : Adjoint R N) (A : Primitive Q R T N f)
  (h : Compares Q R f L)

include X Y A h

theorem difference (x) : T ((L-1) x) = (L-1) (T x) := by
  rw [LinearMap.sub_apply,LinearMap.sub_apply,map_sub,one_apply_eq_self,one_apply_eq_self,
    h.commute X Y A.commute]

variable [FiniteDimensional ℂ V]

theorem decreases (i : ℕ) (x : V) (hx : x ∈ A.H i) : (L-1) x ∈ lower T i := by
  apply in_lower X (A.heads i)
  · exact stable_kernel (difference X Y A h) ((A.heads i).le hx)
  · intro y
    rw [LinearMap.sub_apply,one_apply_eq_self,map_sub,
        intertwine_pow (f := L) (h.commute X Y A.commute)]
    change Q.left y (L ((T^i) x) - (T^i) x) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr ((h _ _).trans (A.pairing i ⟨x,hx⟩ y))

theorem unipotent (ht : T^m = 0) : IsNilpotent (L-1) :=
  ⟨m*m,nilpotent_kernel A.heads ht (difference X Y A h) (decreases X Y A h)⟩

end Isometry

end BMSZ.TypeA.Induction
