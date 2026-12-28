import CombUnipotent.Theory.SiegelPowersLine
import CombUnipotent.Cartans.RealMatrixDetLine

/-! # The determinant and inverse of a compact line rotation -/

noncomputable section

namespace BMSZ.Theory.SiegelPowers
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open ClassicalSpace Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open OrthogonalSum
open Analysis.SectionTen.Moment.Fock.Schrodinger
open SiegelCircle
open Analysis.Polar.Conjugacy Inactive

variable {V : Type} [AddCommGroup V] [Module ℂ V] {P : ClassicalSpace V}
  {z : ℂ} (hd : P.d = -1)

theorem remove {x : V} (hx : P.h x x = 1) {a b : ℂ} (h : a * b = 1) (v : V) :
    phaseLine P x a (phaseLine P x b v) = v := by
  rw [phaseLine_apply,phaseLine_apply_h hx,phaseLine_apply,add_assoc,← add_smul]
  rw [show (b-1) * P.h v x + (a-1) * (b * P.h v x) = 0 by
    linear_combination P.h v x * h,zero_smul,add_zero]

variable [FiniteDimensional ℂ V]
include hd

theorem turn (x : Fock.P P) (hx : P.h x x = 1) (hz : conj z * z = 1) :
    ∃ g : P.realGroup, g.val ∈ P.compactGroup ∧ LinearMap.det (positive P g) = z ∧
    ∀ v, g.val.symm v = phaseLine P (P.J x) z (phaseLine P x (conj z) v) := by
  obtain ⟨g,hg,ha⟩ := paired hd x hx hz
  refine ⟨g,hg,?_,?_⟩
  · let f : Fock.P P →ₗ[ℂ] ℂ :=
      { toFun := fun v ↦ (z-1) * P.h v x
        map_add' := by intros; simp [ClassicalSpace.h,mul_add]
        map_smul' := by intros; simp [ClassicalSpace.h,mul_left_comm] }
    have he : Fock.posK g hg = 1 + f.smulRight x := by
      apply LinearMap.ext
      intro v
      apply Subtype.ext
      change g.val v = v.val + ((z-1)*P.h v x) • x.val
      rw [ha,phaseLine_fix (orthogonal hd v x),phaseLine_apply]
    rw [← Fock.posK_det g hg,he,ClassicalSpace.det_line]
    change 1 + ((z-1) * P.h x x) = z
    rw [hx,mul_one,add_sub_cancel]
  intro v
  have hj : P.h (P.J x) (P.J x) = 1 := by rw [hJ,hx,map_one]
  apply g.val.injective
  rw [LinearEquiv.apply_symm_apply,ha,remove hj hz,remove hx (by rwa [mul_comm])]

end BMSZ.Theory.SiegelPowers
