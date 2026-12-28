import CombUnipotent.Theory.SiegelPowersVanish
import CombUnipotent.Theory.SiegelCircleAction

/-! # Opposite rotations of a positive line and its real conjugate -/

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

include hd
theorem grade_line {x : V} {u : ℂ} (hx : P.L x = u • x) (hu : conj u = -u)
    (z : ℂ) (v : V) :
    phaseLine P x z (P.L v) = P.L (phaseLine P x z v) := by
  have h : P.h (P.L v) x = u * P.h v x := by
    have ht := hL P v (P.L x)
    rw [P.L_sq,hd,hsmul',map_neg,map_one,hx,hsmul',hu,neg_mul,neg_mul,one_mul] at ht
    exact neg_injective ht
  rw [phaseLine_apply,h,phaseLine_apply,map_add,map_smul,hx,smul_smul]
  ring_nf

theorem orthogonal (x y : Fock.P P) : P.h x (P.J y) = 0 := by
  rw [ClassicalSpace.h,P.J_sq,P.L_eq_phase_S,grade_eigen,map_smul,map_smul,
    LinearMap.smul_apply,isotropic_plus P hd _ _ (grade_eigen P x) (grade_eigen P y),smul_zero,smul_zero]

theorem double (x : V) (z : ℂ) :
    phaseLine P (P.J (P.J x)) z = phaseLine P x z := by
  rcases P.ε_cases with h|h <;> simp [P.J_sq,h,hd,phaseLine_neg]

variable [FiniteDimensional ℂ V]
theorem paired (x : Fock.P P) (hx : P.h x x = 1) (hz : conj z * z = 1) :
    ∃ g : P.realGroup, g.val ∈ P.compactGroup ∧ ∀ v,
      g.val v = phaseLine P x z (phaseLine P (P.J x) (conj z) v) := by
  have hm : P.h (P.J x) (P.J x) = 1 := by rw [hJ,hx,map_one]
  have hl : P.L x = Complex.I • x.val := by
    rw [P.L_eq_phase_S,grade_eigen,hd]
    norm_num [ClassicalSpace.phase]
  have hj : P.L (P.J x) = (-Complex.I) • P.J x := by
    rw [← P.comm,hl,map_smulₛₗ,Complex.conj_I]
  apply realize ((phaseLine P x z).comp (phaseLine P (P.J x) (conj z)))
  · intro v
    rw [LinearMap.comp_apply,LinearMap.comp_apply,phaseLine_J,phaseLine_J,double hd,
      starRingEnd_self_apply,phaseLine_comm (orthogonal hd x x)]
  · intro v
    rw [LinearMap.comp_apply,LinearMap.comp_apply,grade_line hd hj (by simp),
      grade_line hd hl Complex.conj_I]
  intro v w
  rw [LinearMap.comp_apply,LinearMap.comp_apply,phaseLine_iso hx (by rwa [mul_comm]),
    phaseLine_iso hm (by rwa [starRingEnd_self_apply])]

end BMSZ.Theory.SiegelPowers
