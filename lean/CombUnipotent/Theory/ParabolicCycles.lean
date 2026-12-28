import CombUnipotent.Cayley.Induction
import CombUnipotent.Cayley.Lines

/-! # The two external comparisons used for Proposition 9.5 -/

noncomputable section

namespace BMSZ.Theory
open Module Orbit ClassicalSpace Analysis SYD Moment.Signed Cayley.KS
open scoped Classical

/-- At a fixed complex orbit, record the associated class, its bundle
presentation and the top-dimensional part of the wavefront cycle.
Only values on bounded Casselman–Wallach classes will be used. -/
structure CycleData {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (C : ClassicalSpace V) (xs : DualPart) where
  X : Type
  bounded : Set X
  B : Fibres (atShape C xs)
  ac : X → B.K
  wf : X → OrbitCycle C xs

namespace CycleData

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {C : ClassicalSpace V}
  {xs : DualPart} {s : Kind} (D : CycleData C xs)

def weak (x : D.X) : GradedCycle C xs := D.B.weak (D.ac x)

/-- Compare multiplicities at orbits paired by compatible sl₂ homomorphisms.
Real orbits on the wavefront side are identified with imaginary orbits by (A.1). -/
def SchmidVilonen (hs : RowType C s 0) : Prop :=
  ∀ x ∈ D.bounded, ∀ O (R : RealClasses C xs),
     correspondence hs (includeGraded O) = includeReal R →
    D.weak x O = D.wf x R

theorem compare (hs : RowType C s 0) (h : D.SchmidVilonen hs) {x : D.X} (hx : x ∈ D.bounded) :
    cycles hs xs (D.wf x) = D.weak x :=
  (cycles_iff hs _ _).mpr (h x hx)

end CycleData

/-- A Levi extension as in Proposition 9.5 determines a source class
by restriction and a target class by normalized smooth induction. The
isotropic subspace fixes the real parabolic and the integer κ. -/
structure ParabolicModel where
  V : Type
  [add : AddCommGroup V]
  [module : Module ℂ V]
  [finite : FiniteDimensional ℂ V]
  C : ClassicalSpace V
  s : Kind
  hs : RowType C s 0
  P : Submodule ℂ V
  hp : Isotropic C P
  xs : DualPart
  source : CycleData hp.adapted.space xs
  target : CycleData C (induceComplex s (finrank ℂ P) xs)
  Levi : Type
  restriction : Levi → source.X
  normalized : Levi → target.X

attribute [instance] ParabolicModel.add ParabolicModel.module ParabolicModel.finite

namespace ParabolicModel

variable (J : ParabolicModel)

/-- The comparisons on the two groups of this particular induction problem. -/
def SchmidVilonen : Prop :=
  J.source.SchmidVilonen (J.hp.adapted.row J.hs) ∧ J.target.SchmidVilonen J.hs

/-- The boundedness statement and the wavefront transformation of Theorem A.3.
The real induction rule here only uses relatively open intersections and
centralizer indices. Its existence, uniqueness and values are proved separately. -/
def Barbasch : Prop :=
  ∀ e, J.restriction e ∈ J.source.bounded → J.normalized e ∈ J.target.bounded ∧
    ∀ F, J.hp.GeometricRule J.s J.xs F →
      J.target.wf (J.normalized e) = F (J.source.wf (J.restriction e))

end ParabolicModel

namespace WavefrontRow
variable (J : ParabolicModel)

/-- The top wavefront identity, with no conclusion about the support
of the graded module. -/
def WavefrontEquation : Prop :=
  ∀ e, J.restriction e ∈ J.source.bounded →
    ∀ F, J.hp.GeometricRule J.s J.xs F →
      J.target.wf (J.normalized e) = F (J.source.wf (J.restriction e))

end WavefrontRow

end BMSZ.Theory
