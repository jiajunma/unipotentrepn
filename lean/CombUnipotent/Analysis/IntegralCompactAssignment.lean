import CombUnipotent.Analysis.IntegralCompactCentral

/-! # The native cycle relation from signed representatives and the vacuum character -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.PolynomialImage
open Module
open scoped Classical

open MeasureTheory MvPolynomial QuotientDual
open scoped ComplexConjugate

open _root_.ILS BMSZ.Orbit BMSZ.Orbit.MYD BMSZ.ClassicalSpace.PolarOrbit
open InductionStep Symplectic
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open

variable {S : Stage} {I : Type} [Fintype I] {P : Paths S.V S.G I}
  {Z : Associated.{0} (Poly S.V) S.native.K MarkedCycle}

variable {G : Type*} [Group G] {s : BMSZ.ClassicalSpace.PolarOrbit.Cover G S.space}
  {ρ : S.native.K →* G} {xs : DualPart}
  {R : Cycle.Reduced.{0} s xs MarkedCycle} {O : OrbitRanks S.V xs}

variable (S : Stage) (hf : (S.native.cover.proj.ker : Set S.G).Finite)
  {O : OrbitRanks S.V xs}

include hf in
theorem doubles : (S.native.paths hf).Doubles :=
  fun j x ↦ ((S.native.axes hf).axis j).add x x

/-- A concrete bounded representation category using the actual fibre assignment. -/
def assigned (hf : (S.native.cover.proj.ker : Set S.G).Finite) (p : Cycle.Placed S.space O) (χ : S.native.K →* ℂ) (hc : Continuous χ)
    (η : S.space.complexK →* ℂ) : InductionStep.Associated.{0} S.G :=
  let J := p.index (scalarCover S)
  stageCycles S (S.native.paths hf)
    ((J.reduced (normal S η)).associated (real_matrix S χ hc).covers)

def withAssignment (hf : (S.native.cover.proj.ker : Set S.G).Finite) (p : Cycle.Placed S.space O) (χ : S.native.K →* ℂ) (hc : Continuous χ)
    (η : S.space.complexK →* ℂ) : Stage :=
  { S with cycles := assigned S hf p χ hc η }

def assignedCategory (p : Cycle.Placed S.space O) (χ : S.native.K →* ℂ) (hc : Continuous χ)
    (η : S.space.complexK →* ℂ)
    (he : DirectionLaw S (S.native.paths hf) (scalarCover S) (realLift S χ))
    (ha : Annihilators (withAssignment S hf p χ hc η) (S.native.paths hf) O) :
    Category (withAssignment S hf p χ hc η) :=
  category (S := withAssignment S hf p χ hc η) (P := S.native.paths hf)
    (real_matrix S χ hc) rfl (S.native.paths_linear hf) he
    ((p.index (scalarCover S)).forgets (normal S η)) ha

end BMSZ.Analysis.SectionTen.Moment.PolynomialImage
