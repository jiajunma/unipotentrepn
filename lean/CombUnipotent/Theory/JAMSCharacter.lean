import Mathlib.Algebra.Lie.SkewAdjoint
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.RingTheory.TwoSidedIdeal.Lattice
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Data.Complex.Basic

/-!
# The central kernel in JAMS (2.1)

Use an upper triangular Borel in the defining representation. Evaluate central elements
on the highest vector of the Verma module of weight λ - ρ. Only the kernel is needed.
This description does not choose a Harish-Chandra isomorphism or a maximal ideal.
-/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Matrix

/-- The complex Lie algebra of the group on the representation side. -/
inductive Family
  | linear
  | orthogonal
  | symplectic
  deriving DecidableEq

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

namespace Family

/-- The zero form imposes no equation in type A. The alternating form is used in
even dimension, with the first half of the antidiagonal positive. -/
def gram (f : Family) (n : ℕ) : Mat n :=
  Matrix.of fun i j ↦
    if i.val + j.val + 1 = n then
      match f with
      | .linear => 0
      | .orthogonal => 1
      | .symplectic => if i.val < n / 2 then 1 else -1
    else 0

abbrev Lie (f : Family) (n : ℕ) := ↥(skewAdjointMatricesLieSubalgebra (f.gram n))

abbrev U (f : Family) (n : ℕ) := UniversalEnvelopingAlgebra ℂ (f.Lie n)

variable {f : Family} {n : ℕ}

/-- Twice the half sum of positive roots, with indexing starting at zero. -/
def twiceRho (f : Family) (n i : ℕ) : ℤ :=
  match f with
  | .linear => (n : ℤ) - 1 - 2 * i
  | .orthogonal => (n : ℤ) - 2 - 2 * i
  | .symplectic => (n : ℤ) - 2 * i

/-- The input list records twice the half-neutral parameter. Only one diagonal
entry from each opposite pair contributes in the orthogonal and symplectic cases. -/
def weight (l : List ℤ) (x : f.Lie n) : ℂ :=
  ∑ i : Fin n, if i.val < l.length then
    (((l.getD i.val 0 - f.twiceRho n i.val : ℤ) : ℂ) / 2) * x.val i i else 0

/-- The left ideal defining the cyclic highest weight vector. -/
def verma (f : Family) (n : ℕ) (l : List ℤ) : Submodule (f.U n) (f.U n) :=
  Submodule.span (f.U n) {a | ∃ x : f.Lie n, (∀ i j, j < i → x.val i j = 0) ∧
    a = UniversalEnvelopingAlgebra.ι ℂ x - algebraMap ℂ (f.U n) (weight l x)}

/-- Adjoint automorphisms coming from the full complex isometry group. The
determinant cover has the same adjoint action as its matrix quotient. -/
def Adjoint (a : f.U n ≃ₐ[ℂ] f.U n) : Prop :=
  ∃ g : (Mat n)ˣ, g.valᵀ * f.gram n * g.val = f.gram n ∧
    ∀ x : f.Lie n, ∃ y : f.Lie n, y.val * g.val = g.val * x.val ∧
      a (UniversalEnvelopingAlgebra.ι ℂ x) = UniversalEnvelopingAlgebra.ι ℂ y

/-- The kernel on the invariant center, including the outer component in type D. -/
def kernel (f : Family) (n : ℕ) (l : List ℤ) : Set (f.U n) :=
  {z | z ∈ Subalgebra.center ℂ (f.U n) ∧
    (∀ a : f.U n ≃ₐ[ℂ] f.U n, Adjoint a → a z = z) ∧ z ∈ f.verma n l}

/-- The proper stable ideals containing the kernel of (2.1). -/
def Over (l : List ℤ) (I : TwoSidedIdeal (f.U n)) : Prop :=
  I ≠ ⊤ ∧ f.kernel n l ⊆ I ∧
    ∀ a : f.U n ≃ₐ[ℂ] f.U n, Adjoint a → ∀ x ∈ I, a x ∈ I

/-- Test (2.2) on every vector. Maximality is in the order of proper stable ideals
above the fixed central kernel. Neither a choice of ideal nor Duflo is a parameter. -/
def Killed {V : Type} [AddCommGroup V] [Module ℂ V] (l : List ℤ)
    (d : f.U n →ₐ[ℂ] Module.End ℂ V) : Prop :=
  ∃ I : TwoSidedIdeal (f.U n), Maximal (Over l) I ∧ ∀ a ∈ I, ∀ v, d a v = 0

end Family
end BMSZ.Theory.Paper.JAMS
