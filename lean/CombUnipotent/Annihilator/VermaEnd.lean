import CombUnipotent.Annihilator.ProjectiveInput

/-!
# Ordinary Verma modules and translation to a singular character

Use both parts of the Duflo–Joseph theorem on an ordinary Verma
module. The filtration and weight statements do not mention the
behavior of a real simple or of a coherent family.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module BMSZ.Theory
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
    {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

/-- Adjoint local finiteness of one operator, with the given
differentiated action on the module. -/
def FiniteAd (D : LieData) (M : Fibre D.U) (f : Module.End ℂ M.V) : Prop :=
  ∃ W : Submodule ℂ (Module.End ℂ M.V), Module.Finite ℂ W ∧ f ∈ W ∧
    ∀ X : D.L, ∀ u ∈ W, M.d (D.gen X) * u - u * M.d (D.gen X) ∈ W

namespace Standards
variable (Z : Standards R Y)

/-- The kernel part (Etingof, Proposition 18.7), in order form. -/
def VermaAnnihilator (c : Central R) : Prop :=
  ∀ ν, ∀ J : TwoSidedIdeal D.U, TypeAPacket.Over (c.χ ν) J → (Z.obj ν).ann ≤ J

/-- The image part (Etingof, Corollary 18.8). -/
def FiniteEnd : Prop :=
  ∀ ν, ∀ f : Module.End ℂ (Z.obj ν).V, FiniteAd D (Z.obj ν) f →
    ∃ r, (Z.obj ν).d r = f

/-- The actual Verma filtration, including all repeated shifts.
The matrix action may be written in any basis of the finite module. -/
def TensorFiltration (T : Tensors Q) : Prop :=
  ∀ (f : T.F) (ν : B.Weight) (n : ℕ)
    (b : Basis (Fin n) ℂ (T.obj f).V) (Δ : D.U →ₐ[ℂ] Matrix (Fin n) (Fin n) D.U),
    (∀ X i j, Δ (D.gen X) i j =
      (if i = j then D.gen X else 0) +
        algebraMap ℂ D.U (b.coord i ((T.obj f).d (D.gen X) (b j)))) →
    ∀ N : Fibre D.U, Fibre.Tensor Δ (Z.obj ν) N →
      ∃ l : List B.Weight, (l : Multiset B.Weight) =
        (T.weights f).map (fun β ↦ ν + β.val) ∧ Series N Z.obj ⊤ l

end Standards

namespace Tensors
variable (T : Tensors Q) (c : Central R)

/-- Exactly one hit on the desired central orbit. -/
def Isolates (lam : B.Weight) (q p : Q.Q) (f : T.F) : Prop :=
  (T.weights f).count (p-q) = 1 ∧ ∀ β ∈ T.weights f,
    c.χ (lam+q.val+β.val) = c.χ (lam+p.val) → β = p-q

/-- An extremal tensor translates from a regular dominant weight to
any dominant weight in the same lattice coset. -/
def Isolating : Prop :=
  ∀ (lam : B.Weight) (q p : Q.Q), R.RegularWeight (lam+q.val) →
    R.DominantWeight (lam+q.val) → R.DominantWeight (lam+p.val) →
    ∃ f, T.Isolates c lam q p f

end Tensors
end BMSZ.Counting.Continuation.AV

namespace BMSZ.LocalAssumptions
open Counting.Continuation.AV

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
    {I : Type} {Y : HighestLabels B I}

class VermaKernel (Z : Standards R Y) (c : Central R) : Prop where
  kernel : Z.VermaAnnihilator c

class VermaEndomorphisms (Z : Standards R Y) : Prop where
  image : Z.FiniteEnd

class VermaFiltration (Z : Standards R Y) (T : Tensors Q) : Prop where
  filtration : Z.TensorFiltration T

class ExtremalWeights (T : Tensors Q) (c : Central R) : Prop where
  isolating : T.Isolating c

end BMSZ.LocalAssumptions
