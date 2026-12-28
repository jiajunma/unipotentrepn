import CombUnipotent.Theory.SiegelFourierAlternating

/-! # The alternating form of a quaternionic null plane on the positive grade -/

noncomputable section

namespace BMSZ.Theory.SiegelFourier
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open ClassicalSpace Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open OrthogonalSum
open Analysis.SectionTen.Moment.Fock.Schrodinger
open Complex (I)

open SiegelSeed
variable {V : Type} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  (D : Frame C) (he : C.ε = 1) (hL : C.d = -1)

def form : LinearMap.BilinForm ℂ (Fock.P C) :=
  C.B.comp (D.proj.comp (Fock.P C).subtype) (Fock.P C).subtype

theorem form_apply (u v : Fock.P C) : form D u v = C.B (D.proj u) v := rfl

include hL

theorem form_plus (x y : D.X) :
    form D (D.plus x) (D.plus y) = -I * C.B x (C.L y) := by
  rw [form_apply,D.plus_proj,D.plus_apply,map_add,D.null x x.prop y y.prop,zero_add,
    C.S_apply,map_smul,smul_eq_mul]
  norm_num [ClassicalSpace.phase,hL]

include he in
theorem alternating : (form D).IsAlt := by
  intro x
  obtain ⟨u,rfl⟩ := D.grade.surjective x
  change form D (D.plus u) (D.plus u) = 0
  have h := C.L_move u.val u.val
  rw [C.B_swap u.val (C.L u.val),he,one_mul,hL,neg_one_mul] at h
  rw [form_plus D hL]
  have hz : C.B u.val (C.L u.val) = 0 := by linear_combination (1/2:ℂ)*h
  rw [hz,mul_zero]

theorem form_witness {x : D.X} (hx : x ≠ 0) :
    form D (D.plus x) (D.plus (D.J x)) ≠ 0 := by
  rw [form_plus D hL]
  refine mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) ?_
  intro hz
  have hp := C.h_pos (show x.val ≠ 0 from fun h ↦ hx (Subtype.ext h))
  rw [ClassicalSpace.h,C.L_move,show C.B x.val (C.L (C.J x.val)) = 0 from hz,mul_zero,
    Complex.zero_re] at hp
  exact (lt_irrefl _ hp)

theorem L_plus (x : Fock.P C) : C.L x = I • x.val := by
  rw [C.L_eq_phase_S,Fock.mem_P.mp x.prop]
  norm_num [ClassicalSpace.phase,hL]

theorem L_proj (x : Fock.P C) : C.L (D.proj x) = I • x.val - I • D.proj x := by
  have h := D.proj_L x
  rw [L_plus hL,map_smul,map_sub,L_plus hL] at h
  rw [h,sub_sub_cancel]

end BMSZ.Theory.SiegelFourier
