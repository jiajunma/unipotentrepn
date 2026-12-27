import CombUnipotent.Theory.InducedUnitaryLevi
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Block

/-! # The complex general linear factor in Counting §2.9 and Construction p. 8 -/

noncomputable section

namespace BMSZ.Theory.GoodUnitary
open MeasureTheory BMSZ.Orbit
open scoped ComplexConjugate

open InducedUnitary UnitaryLift

/-- Coordinates of the standard block parabolic indexed by row lengths. -/
abbrev Slots (b : DualPart) := Σ i : Fin b.length, Fin (b.get i)

abbrev GLc (b : DualPart) := Matrix.GeneralLinearGroup (Slots b) ℂ

theorem rank (b : DualPart) : Fintype.card (Slots b) = b.sum := by
  simp only [Slots,Fintype.card_sigma,Fintype.card_fin,← Fin.sum_ofFn,List.ofFn_get]

/-- The standard upper block triangular parabolic of GL over the complex numbers. -/
def parabolic (b : DualPart) : Subgroup (GLc b) where
  carrier := {g | Matrix.BlockTriangular g.val Sigma.fst}
  one_mem' := Matrix.blockTriangular_one
  mul_mem' := fun ha hb ↦ Matrix.BlockTriangular.mul ha hb
  inv_mem' := by
    intro g hg
    let := g.invertible
    change Matrix.BlockTriangular (g⁻¹ : GLc b).val Sigma.fst
    rw [Matrix.GeneralLinearGroup.coe_inv]
    exact Matrix.blockTriangular_inv_of_blockTriangular hg

theorem mem_parabolic {b : DualPart} (g : GLc b) :
    g ∈ parabolic b ↔ ∀ i j : Slots b, j.1 < i.1 → g.val i j = 0 := by
  constructor
  · intro h i j hij
    exact h hij
  · intro h i j hij
    exact h i j hij

def trivialLine (H : Type) [Group H] : Action H where
  V := ℂ
  act := Representation.trivial ℂ H ℂ
  cont _ := continuous_id

theorem trivial_unitary (H : Type) [Group H] : Unitarizable (trivialLine H) := by
  let U : HilbertMap (trivialLine H) := {
    E := ℂ
    embed := ContinuousLinearMap.id ℂ ℂ
    invariant := fun _ _ _ ↦ rfl }
  exact U.unitarizable Function.injective_id

variable {G : Type} [Group G] [TopologicalSpace G] {Q : Subgroup G} {X : Action G}

/-- Standard smooth induction from the trivial character of Q. The only
measure input is the scalar Jacobian formula in the QK decomposition. -/
structure FromTrivial (Q : Subgroup G) (X : Action G) where
  K : Subgroup G
  [compact : CompactSpace K]
  [meas : MeasurableSpace K]
  [opens : OpensMeasurableSpace K]
  dk : Measure K
  [finite : IsFiniteMeasureOnCompacts dk]
  [support : dk.IsOpenPosMeasure]
  split : Decomposition Q dk
  sections : Sections split (trivialLine Q) X

attribute [instance] FromTrivial.compact FromTrivial.meas FromTrivial.opens
  FromTrivial.finite FromTrivial.support

theorem FromTrivial.unitary (D : FromTrivial Q X) : Unitarizable X :=
  D.sections.unitarizable (trivial_unitary Q)

theorem gl_unitary {b : DualPart} {π : Action (GLc b)}
    (D : FromTrivial (parabolic b) π) : Unitarizable π := D.unitary

end BMSZ.Theory.GoodUnitary
