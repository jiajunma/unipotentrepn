import CombUnipotent.Theory.JAMSCharacter
import CombUnipotent.Theory.InducedUnitaryHilbert
import CombUnipotent.Analysis.NativeCategory

/-! # Matrix derivatives and the smooth type A category of JAMS, p. 5 -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Analysis InducedUnitary Matrix
open ContDiff

variable {G : Type} [Group G] {n : ℕ} {f : Family}

/-- Compare each real one-parameter subgroup in the defining representation with
the derivative of the given action. A single enveloping action works for all paths. -/
def Differentiates [TopologicalSpace G] (m : G → Mat n) (X : Action G)
    (d : f.U n →ₐ[ℂ] Module.End ℂ X.V) : Prop :=
  ∀ c : ℝ → G, OpenCell.Compact.Direction c → ∃ x : f.Lie n,
    (∀ i j, HasDerivAt (fun t ↦ m (c t) i j) (x.val i j) 0) ∧
    ∀ (v : X.V) (L : X.V →L[ℂ] ℂ),
      HasDerivAt (fun t ↦ L (X.act (c t) v)) (L (d (UniversalEnvelopingAlgebra.ι ℂ x) v)) 0

/-- In the real, quaternionic and unitary matrix models the maximal compact is
the inverse image of the positive definite unitary group. -/
def compactSet (m : G → Mat n) : Set G := {g | (m g)ᴴ * m g = 1}

def finiteVector (m : G → Mat n) (X : Action G) (v : X.V) : Prop :=
  FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : compactSet m ↦ X.act k.val v))

def Stable (m : G → Mat n) (X : Action G) (d : f.U n →ₐ[ℂ] Module.End ℂ X.V)
    (S : Submodule ℂ X.V) : Prop :=
  (∀ g ∈ compactSet m, ∀ x ∈ S, X.act g x ∈ S) ∧ ∀ a, ∀ x ∈ S, d a x ∈ S

/-- Ascending and descending chain conditions on algebraic submodules of the whole
compact-finite part. No closedness condition is imposed on these submodules. -/
def FiniteLength (m : G → Mat n) (X : Action G)
    (d : f.U n →ₐ[ℂ] Module.End ℂ X.V) : Prop :=
  ∃ M : Submodule ℂ X.V, (∀ v, v ∈ M ↔ finiteVector m X v) ∧ Stable m X d M ∧
    let parts := {S : Submodule ℂ X.V // S ≤ M ∧ Stable m X d S}
    WellFounded ((· > ·) : parts → parts → Prop) ∧ WellFounded ((· < ·) : parts → parts → Prop)

/-- A polynomial height on a matrix group or its finite cover. -/
def height (m : G → Mat n) (g : G) : ℝ :=
  1 + ∑ i, ∑ j, (‖m g i j‖ + ‖m g⁻¹ i j‖)

/-- The Fréchet, smoothness, moderate growth and Harish-Chandra length tests
on the original type A action. The other six rows use the existing native category. -/
def TypeACW [TopologicalSpace G] (m : G → Mat n) (X : Action G)
    (d : Family.linear.U n →ₐ[ℂ] Module.End ℂ X.V) : Prop :=
  PolynormableSpace ℂ X.V ∧ FirstCountableTopology X.V ∧
    @CompleteSpace X.V (IsTopologicalAddGroup.rightUniformSpace _) ∧
    (∀ v, Continuous fun g ↦ X.act g v) ∧
    (∀ c : ℝ → G, OpenCell.Compact.Direction c → ∀ v (L : X.V →L[ℂ] ℂ),
      ContDiff ℝ ∞ (fun t ↦ L (X.act (c t) v))) ∧
    Symplectic.RadialGrowth.Uniform (height m) (operators X) ∧ FiniteLength m X d

end BMSZ.Theory.Paper.JAMS
