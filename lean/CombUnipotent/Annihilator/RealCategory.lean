import CombUnipotent.Annihilator.CutCategory

/-!
# The real category and its relation to K-finite vectors

The Lie group, the map to the complex group and the full compact group
are those of the original real setting. Growth is measured by continuous
submultiplicative weights. The smooth scalar tests are imposed on every
vector of a Fréchet space.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical

variable {D : LieData} {A : SmoothGroup} {F : RealFormData A D}
  {S : RealSetting F} {I : Type} {B : Flag D} {R : B.Roots} {Q : R.Lattice}

/-- Continuous submultiplicative weight for the moderate growth condition. -/
def GrowthWeight (A : SmoothGroup) (m : A.G → ℝ) :=
  Continuous m ∧ (∀ g, 1 ≤ m g) ∧ ∀ g h, m (g*h) ≤ m g * m h

/-- A smooth Fréchet module of moderate growth with its full admissible
finitely generated module of compact-finite vectors. -/
structure SmoothModule (S : RealSetting F) where
  E : Type
  [add : AddCommGroup E]
  [scalar : Module ℂ E]
  [topology : TopologicalSpace E]
  [group : IsTopologicalAddGroup E]
  [hausdorff : T2Space E]
  [countable : FirstCountableTopology E]
  [locallyConvex : PolynormableSpace ℂ E]
  complete : @CompleteSpace E (IsTopologicalAddGroup.rightUniformSpace _)
  π : A.G →* (E →L[ℂ] E)
  continuous : Continuous (fun p : A.G × E ↦ π p.1 p.2)
  smooth (x : E) (l : E →L[ℂ] ℂ) (X : A.lie) :
    ∃ z, A.Differential X (fun g ↦ l (π g x)) z
  moderate (p : Seminorm ℂ E) : Continuous p →
    ∃ (q : Seminorm ℂ E) (m : A.G → ℝ), Continuous q ∧ GrowthWeight A m ∧
      ∀ g x, p (π g x) ≤ m g * q x
  pair : HCModule S
  inc : pair.M.V →ₗ[ℂ] E
  injective : Function.Injective inc
  range (x : E) : x ∈ LinearMap.range inc ↔
    (Submodule.span ℂ (Set.range fun k ↦ π (S.includeK.hom k) x)).FG
  compact (k v) : inc (pair.action k v) = π (S.includeK.hom k) (inc v)
  derivative (v : pair.M.V) (l : E →L[ℂ] ℂ) (X : A.lie) :
    A.Differential X (fun g ↦ l (π g (inc v))) (l (inc (pair.M.d (D.gen (F.j.map X)) v)))

attribute [instance] SmoothModule.add SmoothModule.scalar SmoothModule.topology SmoothModule.group
  SmoothModule.hausdorff SmoothModule.countable SmoothModule.locallyConvex

/-- The two category inputs to working on the algebraic side. -/
def Globalization (S : RealSetting F) : Prop :=
  (∀ X : HCModule S, ∃ V : SmoothModule S, X.Equivalent V.pair) ∧
    ∀ (V W : SmoothModule S) (f : V.pair.M.V →ₗ[ℂ] W.pair.M.V),
    (∀ r v, f (V.pair.M.d r v) = W.pair.M.d r (f v)) →
    (∀ k v, f (V.pair.action k v) = W.pair.action k (f v)) →
    ∃! g : V.E →L[ℂ] W.E, (∀ h v, g (V.π h v) = W.π h (g v)) ∧
      ∀ v, g (V.inc v) = W.inc (f v)

/-- Finiteness of the set of simple pairs at any fixed character is
separate from the length of any one module. -/
def FiniteReal (X : RealLabels S I) : Prop :=
  (∀ V : HCModule S, ∃ l, PairSeries V X.obj ⊤ l) ∧
  (∀ V : HCModule S, ∀ l m, PairSeries V X.obj ⊤ l → PairSeries V X.obj ⊤ m → l.Perm m) ∧
  ∀ χ, Set.Finite {i | Generalized χ (X.obj i).M}

def RealExistence (S : RealSetting F) : Prop :=
  ∃ (I : Type) (X : RealLabels S I), FiniteReal X

def RealTensorExistence (S : RealSetting F) (T : Tensors Q) : Prop :=
  Analytic S Q → ∀ (I : Type) (X : RealLabels S I), FiniteReal X → Nonempty (RealProducts T X)

def HCModule.RepS (L : Set (Dual ℂ D.L)) (V : HCModule S) := D.pbw.av V.M ⊆ L

theorem HCModule.series_iff {X : I → HCModule S} {V : HCModule S} {l : List I}
    (h : PairSeries V X ⊤ l) (L : Set (Dual ℂ D.L)) :
    V.RepS L ↔ ∀ i ∈ l, (X i).RepS L :=
  D.pbw.series_iff h.forget L

end BMSZ.Counting.Continuation.AV

namespace BMSZ.LocalAssumptions
open Counting.Continuation.AV

variable {D : LieData} {A : SmoothGroup} {F : RealFormData A D}
  {B : Flag D} {R : B.Roots} {Q : R.Lattice}

class RealCategory (S : RealSetting F) : Prop where
  globalization : Globalization S
  labels : RealExistence S
  tensors {B : Flag D} {R : B.Roots} {Q : R.Lattice} (T : Tensors Q) :
    RealTensorExistence S T

end BMSZ.LocalAssumptions
