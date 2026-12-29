import CombUnipotent.Analysis.IntegralFockDoubleFinite
import CombUnipotent.Analysis.IntegralFockNative
import CombUnipotent.Analysis.IntegralFockBaire
import CombUnipotent.Analysis.IntegralFockSmooth
import CombUnipotent.Analysis.IntegralTenPrincipal
import CombUnipotent.Analysis.StarGenerationAlgebraic
import CombUnipotent.Analysis.OpenCellCompactDirection
import CombUnipotent.Analysis.SymplecticGrowthTensor

/-!
# The smooth category of the real group in JAMS

Test smoothness on the one-parameter subgroups. On the K-finite module use
the compact action and the real noncompact axes of the matrix model. Their
complex span gives the noncompact directions. The chain conditions below
are algebraic, with no closedness condition on a submodule.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen

open MeasureTheory QuotientDual StarExact.Decay Moment

namespace HarishChandra

variable {V G K I E : Type} [Group G] [Group K] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  {P : Paths V G I} {π : G →* (E →L[ℂ] E)}

def Stable (i : K →* G) (D : Differential P π) (M : Submodule ℂ E) : Prop :=
  M ≤ finiteSpace i π ∧
    (∀ k x, x ∈ M → π (i k) x ∈ M) ∧
    ∀ j x, x ∈ M → D.atLine j x ∈ M

abbrev Parts (i : K →* G) (D : Differential P π) :=
  {M : Submodule ℂ E // Stable (π := π) i D M}

/-- Finite length of the Harish-Chandra module, expressed by the two
chain conditions for its (Lie algebra, K)-submodules. -/
structure FiniteLength (i : K →* G) (D : Differential P π) : Prop where
  stable : Stable (π := π) i D (finiteSpace i π)
  acc : WellFounded ((· > ·) : Parts (π := π) i D → _ → Prop)
  dcc : WellFounded ((· < ·) : Parts (π := π) i D → _ → Prop)

end HarishChandra

namespace InductionStep.ClassicalGroup

open Symplectic.RadialGrowth OpenCell
open ContDiff

variable {A : ClassicalGroup} {E : Type} [AddCommGroup E] [Module ℂ E]
  [TopologicalSpace E] [IsTopologicalAddGroup E]

/-- The smooth Fréchet and moderate growth conditions, prior to imposing
a length condition. The scalar tests use every vector and continuous
linear functional and all continuous real one-parameter subgroups. -/
structure SmoothModerate (A : ClassicalGroup) (π : A.G →* (E →L[ℂ] E)) : Prop where
  poly : PolynormableSpace ℂ E
  separated : T2Space E
  count : FirstCountableTopology E
  complete : @CompleteSpace E (IsTopologicalAddGroup.rightUniformSpace _)
  strong : ∀ x, Continuous fun g ↦ π g x
  smooth : ∀ p : ℝ → A.G, Compact.Direction p → ∀ x (L : E →L[ℂ] ℂ),
    ContDiff ℝ ∞ (fun t ↦ L (π (p t) x))
  growth : Uniform (weight A.native.coord) π

/-- JAMS, p. 5. The cover fixes the lifts of the real noncompact axes.
No globalization, duality, theta correspondence or integral hypothesis is
included in this definition. -/
structure CasselmanWallach (d : A.CoverData) (π : A.G →* (E →L[ℂ] E)) : Prop
    extends SmoothModerate A π where
  length : ∃ D : Differential (A.native.paths d.finite) π,
    HarishChandra.FiniteLength (π := π) A.native.K.subtype D

variable {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]

/-- JAMS, p. 34. Both sides are smooth representations in the preceding
category, paired by an invariant continuous nondegenerate bilinear form. -/
structure Contragredient (d : A.CoverData) (π : A.G →* (E →L[ℂ] E))
    (σ : A.G →* (V →L[ℂ] V)) (J : Pairing E V) : Prop where
  left : CasselmanWallach d π
  right : CasselmanWallach d σ
  pairing : QuotientDual.Paired π σ J

end InductionStep.ClassicalGroup
end BMSZ.Analysis.SectionTen
