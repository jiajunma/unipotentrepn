import CombUnipotent.Homogeneous.TransferPositive

/-! # The reduced formula, positivity and all ideal layers -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open scoped Classical Fibres

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {C : ClassicalSpace V} {s : Cover G C} {xs : DualPart}

variable [FiniteDimensional ℂ V]

variable {W H : Type} [AddCommGroup W] [Module ℂ W] [Group H] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {t : Cover H P} {ys : DualPart}
open scoped TensorProduct

open Fock Orbit.Levi OrbitFibre
variable {ι : Type} [Fintype ι]
  [Algebra (Analysis.SectionTen.Moment.Poly V) (Pol ι)]
  [Algebra (Analysis.SectionTen.Moment.Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Analysis.SectionTen.Moment.Poly V)
    (Analysis.SectionTen.Moment.Poly W) H a}
  (Z : AC.Model s t α β b)

/-- The exact remaining obligations in the geometric lift statement.
Positivity and the identities on thickenings follow from these two tests. -/
theorem geometric_criterion (xs : DualPart) :
    AC.GeometricMap Z xs ↔
    (AC.ClassicalCover s → AC.ClassicalCover t →
      Stabilizer.VacuumSquares s t C.gradingSignature P.gradingSignature →
      ∀ h : DualPart.RegularDescent xs (finrank ℂ V), ∀ hx : (shape P xs).Nonempty,
        ∃ L : AC.KGroup s (DualPart.momentDescent xs (finrank ℂ V)) →+
          AC.KGroup (dualCover t) xs, AC.OnGenerators L ∧ AC.ReducedFormula Z (Z.polar h hx) L) := by
  constructor
  · intro g hs ht hv h hx
    obtain ⟨L,_,hg,hr,_⟩ := g hs ht hv h hx
    exact ⟨L,hg,hr⟩
  intro g hs ht hv h hx
  obtain ⟨L,hg,hr⟩ := g hs ht hv h hx
  refine ⟨L,monotone_on_generators L hg,hg,hr,?_⟩
  intro X _ _ _ _ _ u d hd m _
  exact hr.layers hd m

variable (hs : AC.ClassicalCover s) (ht : AC.ClassicalCover t)
  {c : Polarized P C xs α β}
  {L : AC.KGroup s (DualPart.momentDescent xs (finrank ℂ V)) →+ AC.KGroup (dualCover t) xs}
  {X : Type} [AddCommGroup X] [Module (Analysis.SectionTen.Moment.Poly V) X]
  [Module ℂ X] [IsScalarTower ℂ (Analysis.SectionTen.Moment.Poly V) X]
  [IsNoetherian (Analysis.SectionTen.Moment.Poly V) X]
  {u : G → X →+ X} {d : Compatible s u}

omit [IsNoetherian (Analysis.SectionTen.Moment.Poly V) X] in
/-- The reduced module formula in the bundle presentation. -/
theorem transfer_reduced [Module.Finite (Analysis.SectionTen.Moment.Poly V) X]
    (hr : AC.ReducedFormula Z c L) (hd : AC.Rational s (AC.compactOp d))
    (hI : input C xs ≤ Module.annihilator (Analysis.SectionTen.Moment.Poly V) X) :
    transfer hs ht L ((classicalOrder hs _).symm
      (AC.reducedClass d (DualPart.momentDescent xs (finrank ℂ V)))) =
      (classicalOrder (dual_classical ht) xs).symm ((AC.table t xs).lift Z.actions c d) :=
  (transfer_formula hs ht L).mpr (hr X d hd hI)

/-- In the bundle presentation the identity holds at every finite stage,
including stages before the ideal power kills the module. -/
theorem transfer_layers (hr : AC.ReducedFormula Z c L) (hd : AC.Rational s (AC.compactOp d))
    (m : ℕ) :
    transfer hs ht L ((classicalOrder hs _).symm (AC.allLayers d xs m)) =
      (classicalOrder (dual_classical ht) xs).symm ((AC.table t xs).upper Z.actions c d m) :=
  (transfer_formula hs ht L).mpr (hr.layers hd m)

end BMSZ.Homogeneous
