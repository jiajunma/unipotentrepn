import CombUnipotent.Theory.SiegelSymTwistIndex
import CombUnipotent.Theory.SiegelSeedExistence

/-! # The oscillator seed has the signed signature index -/

noncomputable section

namespace BMSZ.Theory.SiegelSymGeometry
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace
open GoodIntegral.OscillatorChoice.Rallis
open GoodIntegral.OscillatorChoice
attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open

open Module ClassicalGroup.Family
open SiegelBarrier (Simple Stable Coefficient Weight)
open ClassicalGroup.Family.SiegelFactors
open SiegelSymSpectrum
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
open GradeBasis
open SiegelCharacter (determinant sign)
open SiegelFrobenius (weight)

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ} {L : Sections R}
  {B : ScalarSection u ψ L} {n : ℕ}

variable (P : SiegelProblem)

theorem basis (h : P.s = .B ∨ P.s = .D) : Nonempty (GradeBasis P.R (P.xs.sum-1)) := by
  have hc : P.s = .B ∨ P.s = .D ∨ P.s = .Cstar := h.imp_right Or.inl
  apply GradeBasis.exists_basis _ (SiegelPowers.Signatures.grading P hc)
  · rw [SiegelPowers.Signatures.rank P hc]
    rcases h with h|h <;> simp [h]
  rw [P.R.native.matched.eps,Polar.Lie.sign,Polar.Lie.diagonal]
  rcases h with hb|hd
  · rw [SiegelLift.metaplectic P.family P.factors.k hb]
    rfl
  rw [SiegelBoundary.real_kind (F := P.family) P.factors.k hd]
  rfl

def imbalance (i : Cases P.s P.xs) : ℤ := -((i.val.1.1 : ℤ) - i.val.1.2)

theorem odd (hb : P.s = .B) (i : Cases P.s P.xs) : imbalance P i % 2 = 1 := by
  have hi := SiegelPowers.Signatures.size P i
  have hp := P.setup.parity
  simp only [hb,↓reduceIte] at hp
  unfold imbalance
  omega

theorem fourth (hb : P.s = .B) (i : Cases P.s P.xs) (a : P.R.native.K) :
    weight P.family i a ^ 4 = delta P.R a ^ imbalance P i := by
  let l := (P.family.phase i).large.standard.line
  have h : l.value a.val ^ 2 = Quat.det P.R a :=
    l.square (SiegelLift.metaplectic P.family i hb) _ a.prop
  rw [SiegelFrobenius.metaplectic P i hb,delta_apply,← h,← pow_mul,imbalance]
  rw [← zpow_natCast,← zpow_mul,← zpow_natCast,← zpow_mul,mul_comm]

theorem seed (hb : P.s = .B) :
    Index P.factors.chart (SiegelSeed.character P.factors.chart.frame.native hb)
      (imbalance P P.factors.k) := by
  refine ⟨_,SiegelFrobenius.regular P.family P.factors.k,?_,fourth P hb P.factors.k⟩
  intro b
  exact (SiegelSeed.phase_compact (P.family.d P.factors.k)
    (SiegelSeed.native P.factors.chart.frame.native hb) (P.family.phase P.factors.k)
    (SiegelSeed.keeps _ (inside P.factors.chart b)) b.val.prop).trans
      (SiegelPowers.Signatures.value P (.inl hb) P.factors.k b.val)

end BMSZ.Theory.SiegelSymGeometry
