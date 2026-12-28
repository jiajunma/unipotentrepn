import CombUnipotent.Theory.GoodIntegralConjugate

/-! # Complex conjugation for the unitary inducing parameters of (7.21) -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open MeasureTheory Filter Topology
open scoped Classical ComplexConjugate

namespace Directional

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms
open Analysis.RootDensity

attribute [local instance] ClassicalGroup.dk_compact

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ}
  {L L' : Sections R}

theorem unitary_parameter (h : s ≠ .Cstar) (h' : s ≠ .Dstar) :
    parameter s = 0 := by
  cases s <;> simp_all [parameter]

theorem character_norm (h : s ≠ .Cstar) (h' : s ≠ .Dstar)
    (hψ : u.frame.native.Natural ψ) (p : u.frame.native.large) : ‖ψ p‖ = 1 := by
  have a := CharacterPower.exponent _ _ _ _ _ _ hψ.power p
  rw [unitary_parameter h h',Real.rpow_zero] at a
  exact a

theorem conjugate_character (h : ∀ p, ‖ψ p‖ = 1) (p : u.frame.native.large) :
    u.frame.native.char (reciprocal ψ) p = conj (u.frame.native.char ψ p) := by
  have e : reciprocal ψ p = conj (ψ p) := by
    apply mul_left_cancel₀ (isUnit_iff_ne_zero.mp ((Group.isUnit p).map ψ))
    change ψ p * ψ p⁻¹ = _
    rw [← map_mul,mul_inv_cancel,map_one,Complex.mul_conj,Complex.normSq_eq_norm_sq,h]
    norm_num
  simp only [NativePlane.char,induce,MonoidHom.mul_apply,e,map_mul,deltaHalf,
    MonoidHom.coe_mk,OneHom.coe_mk,Complex.conj_ofReal]

end Directional

end BMSZ.Theory.GoodIntegral
