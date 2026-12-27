import CombUnipotent.Analysis.CompactVacuumSquare

/-! # Phases on one complex line -/

noncomputable section
namespace BMSZ.Analysis.Symplectic.Two

open RootDensity Heisenberg ClassicalSpace OrthogonalSum

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W}

namespace Inactive
open Polar.Conjugacy Module
open scoped ComplexConjugate


variable {x y : V} {u z : ℂ}

def phaseLine (C : ClassicalSpace V) (x : V) (z : ℂ) : End ℂ V :=
  1 + (z-1) • line C x x

theorem phaseLine_apply (C : ClassicalSpace V) (x : V) (z : ℂ) (v : V) :
    phaseLine C x z v = v + ((z-1) * C.h v x) • x := by
  simp [phaseLine,line_apply,smul_smul]

theorem phaseLine_self (hx : C.h x x = 1) (z : ℂ) : phaseLine C x z x = z • x := by
  rw [phaseLine_apply,hx,mul_one,sub_smul,one_smul,add_sub_cancel]

theorem phaseLine_neg (C : ClassicalSpace V) (x : V) (z : ℂ) :
    phaseLine C (-x) z = phaseLine C x z := by rw [phaseLine,phaseLine,line_neg]

theorem phaseLine_iso (hx : C.h x x = 1) (hz : z * conj z = 1) (v w : V) :
    C.h (phaseLine C x z v) (phaseLine C x z w) = C.h v w := by
  rw [phaseLine_apply,phaseLine_apply,hadd,hsmul,hadd',hadd',hsmul',hsmul',hx,
    map_mul,map_sub,map_one,C.h_conj]
  linear_combination C.h v x * C.h x w * hz

theorem phaseLine_L (hx : C.L x = u • x) (hu : conj u = u) (hd : C.d = 1) (z : ℂ) (v : V) :
    phaseLine C x z (C.L v) = C.L (phaseLine C x z v) := by
  have h : C.h (C.L v) x = u * C.h v x := by
    have ht := hL C v (C.L x)
    rw [C.L_sq,hd,one_smul,hx,hsmul',hu] at ht
    exact ht
  rw [phaseLine_apply,h,phaseLine_apply,map_add,map_smul,hx,smul_smul]
  ring_nf

theorem phaseLine_J (C : ClassicalSpace V) (x : V) (z : ℂ) (v : V) :
    C.J (phaseLine C x z v) = phaseLine C (C.J x) (conj z) (C.J v) := by
  rw [phaseLine_apply,map_add,map_smulₛₗ,phaseLine_apply,hJ,map_mul,map_sub,map_one]

theorem phaseLine_comm (hu : C.h x y = 0) (z w : ℂ) (v : V) :
    phaseLine C x z (phaseLine C y w v) = phaseLine C y w (phaseLine C x z v) := by
  have h : C.h y x = 0 := by rw [← C.h_conj,hu,map_zero]
  rw [phaseLine_apply,phaseLine_apply,phaseLine_apply,phaseLine_apply,hadd,hadd,hsmul,
    hsmul,hu,h,mul_zero,mul_zero,add_zero,add_zero,add_right_comm]

theorem phaseLine_fix (hu : C.h y x = 0) (z : ℂ) : phaseLine C x z y = y := by
  rw [phaseLine_apply,hu,mul_zero,zero_smul,add_zero]

theorem phaseLine_project (x v w : V) (C : ClassicalSpace V) (z : ℂ)
    (hv : C.h v w = 0) (hx : C.h x w = 0) :
    C.h (phaseLine C x z v) w = 0 := by
  rw [phaseLine_apply,hadd,hsmul,hx,hv,mul_zero,add_zero]

theorem phaseLine_apply_h (hx : C.h x x = 1) (z : ℂ) (v : V) :
    C.h (phaseLine C x z v) x = z * C.h v x := by
  rw [phaseLine_apply,hadd,hsmul,hx]
  ring

end Inactive
end BMSZ.Analysis.Symplectic.Two
