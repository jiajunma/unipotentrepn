import CombUnipotent.Theory.GoodIntegralOscillatorTubeRelative

/-! # The polynomial identity for the two opposite compact weights -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open


namespace Tube
open Module ClassicalGroup.Family
open SiegelBarrier (Simple Stable Coefficient)
open Fischer Fischer.Skew Fischer.Skew.Compact Fischer.Skew.Compact.Casimir
open ClassicalGroup.Family.SiegelFactors

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ} {L : Sections R}
  {B : ScalarSection u ψ L} {n : ℕ}
open SiegelSeed
open scoped Matrix
open Analysis.OpenCell.Compact
open Analysis.Polar.Lie (real)
open ClassicalSpace
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
attribute [local instance] dk_left dk_inv locally σfinite inv
  NativePlane.locally_small NativePlane.locally_large
open Complex (I)
open Analysis.Symplectic.OrthogonalSum

namespace GradeBasis
variable (e : GradeBasis R n)
open MvPolynomial
open Pf
variable (B : ScalarSection u ψ L) (hc : s = .Cstar) (hψ : u.frame.native.Natural ψ)

open Motion
variable {d : ℕ} {f p : Polynomials n} {w : Fin n → ℤ}
  (hf : Alternating f) (hp : Model p w)
  (he : ∀ x, eval (e.point u false x) f = Quat.det R x ^ d * eval (e.point u true x) p)
include B hc hψ he

theorem derivatives (x : R.native.K) (i j : Point (Fin n)) :
    eval (e.point u false x) (field (Skew.row i j) f) =
      eval (e.point u false x) (field (Skew.row i j) (e.power u d)) *
        eval (e.point u true x) p -
      Quat.det R x ^ d * eval (e.point u true x) (field (Skew.row j i) p) := by
  have h := e.matching (B := B) hc hψ (f := f) (t := e.power u d) (p := p)
    (fun y ↦ by rw [e.at_power (B := B) hc hψ,he]) x
  rw [h.row,e.at_power (B := B) hc hψ]

include hf hp

theorem opposite_raise (i j : Point (Fin n)) (h : j.1 < i.1) :
    field (Skew.row i j) f = 0 := by
  have hn : j ≠ i := fun hij ↦ h.ne (congrArg Prod.fst hij)
  apply e.faithful B hc hψ false 0 (Fischer.Skew.Compact.stable n i j f hf)
  apply (e.vanishes B hc hψ false 0 _).mpr
  intro x
  rw [e.derivatives (B := B) hc hψ he,e.off_power _ _ _ _ hn.symm,hp.raise _ _ h.le hn,
    map_zero,map_zero,mul_zero,zero_mul,sub_zero]

theorem opposite_weight (i : Point (Fin n)) :
    field (Skew.row i i) f = ((d:ℂ) - (w i.1:ℂ)) • f := by
  apply sub_eq_zero.mp
  apply e.faithful B hc hψ false 0 ((skewSpace n).sub_mem
    (Fischer.Skew.Compact.stable n i i f hf) ((skewSpace n).smul_mem _ hf))
  apply (e.vanishes B hc hψ false 0 _).mpr
  intro x
  rw [map_sub,e.derivatives (B := B) hc hψ he,e.weight_power,hp.degree]
  simp only [smul_eq_C_mul,map_mul,eval_C,e.at_power (B := B) hc hψ,he]
  ring

end GradeBasis
end Tube
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
