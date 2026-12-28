import CombUnipotent.Theory.GoodIntegralOscillatorTubeKernel
import CombUnipotent.Theory.GoodIntegralOscillatorTubeSeparation

/-! # Faithfulness of the compact skew polynomial model -/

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
open Analysis.OpenCell.Compact
open MvPolynomial
variable (B : ScalarSection u ψ L) (hc : s = .Cstar) (hψ : u.frame.native.Natural ψ)

variable (b : Bool) (a : ℤ)

theorem faithful {p : Polynomials n} (hp : Alternating p)
    (h₀ : (e.picture B hc hψ).embed b a p = 0) : p = 0 := by
  let T : Polynomials n → Prop := fun q ↦
    Alternating q ∧ (e.picture B hc hψ).embed b a q = 0
  refine differential_test (T := T) (e.point u b 1)
    (fun q h ↦ (e.vanishes B hc hψ b a q).mp h.2 1) ?_ ⟨hp,h₀⟩
  exact fun q h i ↦ ⟨Pf.skew_partial h.1 i,e.gradient B hc hψ b a q h.1 h.2 i⟩

theorem injective_skew : Set.InjOn ((e.picture B hc hψ).embed b a)
    (skewSpace n : Set (Polynomials n)) := by
  intro p hp q hq he
  apply sub_eq_zero.mp
  apply e.faithful B hc hψ b a ((skewSpace n).sub_mem hp hq)
  rw [map_sub,he,sub_self]

theorem nonzero {p : Polynomials n} {x : Fin n → ℤ} (hp : Model p x) :
    (e.picture B hc hψ).embed b a p ≠ 0 :=
  fun h ↦ hp.ne (e.faithful B hc hψ b a hp.skew h)

end GradeBasis
end Tube
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
