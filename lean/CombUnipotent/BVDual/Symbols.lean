import CombUnipotent.Analysis.IntegralTenGradedSub
import CombUnipotent.Theory.CentralInvariant
import CombUnipotent.Theory.LocalRows
import CombUnipotent.Orbit.LeviFullClosure

/-! # The graded ideal and trace coordinates before registering the external inputs -/

noncomputable section
namespace BMSZ.Theory.BVDual
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep Analysis.SectionTen.Moment
open ClassicalSpace Orbit Orbit.Levi Counting DualPart Module
open scoped Classical

variable {S : Stage}

/-- The filtration is indexed starting with zero. The section in layer
one is the scalar one. Polynomial variables index a generating family
of the next filtered piece, allowing linear dependencies. -/
structure Symbols (S : Stage) where
  W : Submodule ℂ S.R
  finite : W.FG
  generates : Algebra.adjoin ℂ (W : Set S.R) = ⊤
  layers : Layers W S.R
  powers : ∀ n, layers.space (n+1) = W ^ n
  index : Coordinate W →ₗ[ℂ] W
  onto : Function.Surjective index
  multiply : ∀ a, layers.act a = LinearMap.mulLeft ℂ (index a).val
  natural : S.R →ₐ[ℂ] End ℂ S.V
  contains : S.space.g ≤ W.map natural.toLinearMap

namespace Symbols
variable (B : Symbols S)

/-- The class of the identity operator in the associated graded algebra. -/
def unit : B.layers.Gr :=
  B.layers.term 1 ⟨1,by
    rw [B.powers 0,pow_zero]
    exact Submodule.mem_one.mpr ⟨1,map_one _⟩⟩

/-- The symbol of a generator paired with a matrix via the trace form. -/
def point (x : End ℂ S.V) (a : Coordinate B.W) : ℂ :=
  LinearMap.trace ℂ S.V (B.natural (B.index a).val * x)

/-- Vanishing of all polynomials mapping to the graded ideal, in the
complex Lie algebra of the given form. -/
def locus (I : TwoSidedIdeal S.R) : Set (End ℂ S.V) :=
  {x | x ∈ S.space.g ∧ ∀ p : Poly B.W,
    p • B.unit ∈ firstTerms B.layers (I.asIdeal.restrictScalars ℂ) →
      MvPolynomial.eval (B.point x) p = 0}

theorem antitone : Antitone B.locus := by
  intro I J h x hx
  refine ⟨hx.1,fun p hp ↦ hx.2 p ?_⟩
  exact firstTerms_le (F := B.layers)
    (show I.asIdeal.restrictScalars ℂ ≤ J.asIdeal.restrictScalars ℂ from h) hp

end Symbols

end BMSZ.Theory.BVDual
