import CombUnipotent.Cartans.RealMatrixSpBasis

/-! # The conjugation operator on primary seed vectors -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Regular
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module Module.End
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

open Regular Standard Sum
variable {C : ClassicalSpace V}
namespace Element
variable (R : Element C)

open Lines
namespace Layout
variable {R : Element C} (X : R.Layout)

theorem conjugate_pair (j : Fin X.t) :
    C.J (X.start (inl (j,false))) = K C (X.seed (inl (j,true))) := by
  rw [seed,K,map_smul,C.L_sq,smul_smul,C.d_sq,one_smul]

theorem conjugate_second (j : Fin X.t) :
    C.J (X.seed (inl (j,true))) = C.d • K C (X.start (inl (j,false))) := by
  have hd : conj C.d = C.d := X.data.d_conj
  rw [seed,map_smulₛₗ,hd]; rfl

theorem conjugate_plane (p : Fin X.s ⊕ Fin X.r) :
    C.J (X.start (inr (inl p))) =
      (signs (C := C)).phase p • K C (X.start (inr (inl p))) := by
  have he : C.L (X.start (inr (inl p))) =
      (signs (C := C)).phase p • X.start (inr (inl p)) := X.compact p
  have hs : (signs (C := C)).phase p * conj ((signs (C := C)).phase p) = 1 := by
    unfold Signs.phase
    split_ifs <;> simp
  rw [K,he,map_smulₛₗ,smul_smul,hs,one_smul]

theorem conjugate_split (a : Fin X.a) :
    C.J (X.start (inr (inr a))) = X.start (inr (inr a)) := by
  have he : R.bar (X.axes (inr (inr a),false)) = X.axes (inr (inr a),false) := by
    rw [← X.bar]
    norm_num [Lines.bar,onLines_apply,realAction]
  rw [start,R.J_weights (X.real a),he]

theorem conjugate_seed (i : X.Axis) :
    C.J (X.v (i,false)) = X.data.j (i,false) • X.v (X.data.bar (i,false)) := by
  rcases i with ⟨j,_|_⟩|(p|a) <;>
    norm_num [data,Signs.model,Signs.j,Signs.k,Lines.bar,onLines_apply,realAction,
      Lines.compact,complexPair]
  · exact X.conjugate_pair j
  · exact X.conjugate_second j
  · exact X.conjugate_plane p
  · exact X.conjugate_split a

end Layout

end Element

end BMSZ.Counting.RealMatrix.Regular
