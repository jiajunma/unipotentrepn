import CombUnipotent.Theory.SiegelResidualExact

/-! # A distribution and principal series criterion for Lemma 7.9(d) -/

noncomputable section

namespace BMSZ.Theory.SiegelResidual
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open SiegelFrobenius MeasureTheory

attribute [local instance] model_poly polynormable_quotient first_quotient full_smul full_t2
  dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large
open Diagonal.Forms StarExact.IntegralTests
variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} (P : F.SiegelFactors) (Z : F.Residue (Lower xs))

/-- These tests concern only compact types in the reciprocal scalar
series. The definition is independent of any intertwiner into it. -/
def OppositeTypes : Prop :=
  ∀ L, Nonempty (Dual P L) → Disjoint Z L

/-- Classical closed-image facts at the three types of source and target. -/
structure ClosedData : Prop where
  upper : ClosedSum P
  lower : ∀ L, Nonempty (Dual P L) → ClosedLower Z L
  quotient : ClosedImages (factor P).τ Z.action

/-- All the data before comparison. In particular, no morphism between
a full lift and a principal series occurs among the inputs. -/
structure Data where
  evaluations : Evaluations P Z
  boundary : Boundary P
  signs : SignsMatch Z
  simple : Simple Z
  test : Set (R.G → ℂ)
  duality : ∀ j, SmoothDual Z j test
  factorization : Factor P test
  closed : ClosedData P Z
  upper : Separate P
  lower : OppositeTypes P Z
  length : AtMost (factor P).τ (xs.sum + 1)

theorem residual (hs : s = .Cstar) (hsetup : Setup s xs q) (d : Data P Z) :
    P.Decomposition := by
  obtain ⟨L,⟨B⟩⟩ := GoodIntegral.Directional.reciprocal_exists (chart P)
    (P.natural _).continuous
  let u := fun i ↦ Classical.choice (copy P i d.boundary)
  let e := fun j ↦ Classical.choice (image P Z B j d.evaluations)
  let p := fun j ↦ Classical.choice
    (projection P Z B j (d.duality j) d.factorization (e (reverse j)))
  exact sequence P Z B d.duality e p hs hsetup u d.closed.upper d.upper d.signs
    d.simple (d.closed.lower L ⟨B⟩) (d.lower L ⟨B⟩) d.closed.quotient d.length

theorem rallis (Q : SiegelProblem) (hs : Q.s = .Cstar)
    (Z : Q.family.Residue (Lower Q.xs)) (h : Data Q.factors Z) : Q.Rallis :=
  residual Q.factors Z hs Q.setup h

end BMSZ.Theory.SiegelResidual
