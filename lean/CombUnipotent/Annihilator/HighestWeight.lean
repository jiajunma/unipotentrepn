import CombUnipotent.Annihilator.HarishChandra
import CombUnipotent.Annihilator.PBW
import Mathlib.Algebra.Lie.CartanSubalgebra

/-!
# Counting §§3.1–3.2 on a complex reductive Lie algebra

Weights are linear forms on the chosen Cartan. Infinitesimal characters
are normalized by the Verma module of highest weight ν minus ρ. The larger
category in §3.2 requires local Borel finiteness and finite generation.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module BMSZ.Theory
open scoped Classical

variable {D : LieData}

/-- A Cartan in a Borel, with the projection to the abelianization. -/
structure Flag (D : LieData) where
  reductive : D.Reductive
  b : LieSubalgebra ℂ D.L
  solvable : LieAlgebra.IsSolvable b
  maximal (c : LieSubalgebra ℂ D.L) : LieAlgebra.IsSolvable c → b ≤ c → c ≤ b
  h : LieSubalgebra ℂ D.L
  cartan : h.IsCartanSubalgebra
  le : h ≤ b
  pr : b →ₗ[ℂ] h
  fixes (X : h) : pr ⟨X.val,le X.prop⟩ = X
  bracket (X Y : b) : pr ⁅X,Y⁆ = 0

namespace Flag
variable (B : Flag D)

abbrev Weight := Dual ℂ B.h

def HasRoot (α : B.Weight) (X : D.L) :=
  X ≠ 0 ∧ ∀ H : B.h, ⁅H.val,X⁆ = α H • X

def Positive (α : B.Weight) := α ≠ 0 ∧ ∃ X ∈ B.b, B.HasRoot α X

/-- Objects of Rep(𝔤,𝔟), including generalized weights. -/
def LocallyFinite (M : Fibre D.U) : Prop :=
  ∀ x : M.V, ∃ U : Submodule ℂ M.V, U.FG ∧ x ∈ U ∧
    ∀ X : B.b, ∀ y ∈ U, M.d (D.gen X.val) y ∈ U

def Rep (M : Fibre D.U) := Generated M ∧ B.LocallyFinite M

/-- A finite positive system enumerated without multiplicities. The
bracket normalization determines the positive coroot. -/
structure Roots (B : Flag D) where
  positive : Finset B.Weight
  complete (α) : α ∈ positive ↔ B.Positive α
  coroot : B.Weight → B.h
  pair (α) : α ∈ positive → α (coroot α) = 2
  root_pair (α) : α ∈ positive →
    ∃ e f, B.HasRoot α e ∧ B.HasRoot (-α) f ∧ ⁅e,f⁆ = (coroot α).val

end Flag

namespace Flag.Roots
variable {B : Flag D} (R : B.Roots)

def rho : B.Weight := (2 : ℂ)⁻¹ • ∑ α ∈ R.positive, α

/-- The convention in (3.3) is meaningful also for nonreal parameters. -/
def DominantWeight (ν : B.Weight) : Prop :=
  ∀ α ∈ R.positive, ∀ n : ℕ, ν (R.coroot α) ≠ -((n : ℂ) + 1)

def RegularWeight (ν : B.Weight) : Prop := ∀ α ∈ R.positive, ν (R.coroot α) ≠ 0

def integral (ν : B.Weight) (α : B.Weight) := ∃ n : ℤ, ν (R.coroot α) = (n : ℂ)

def rootLattice : AddSubgroup B.Weight := AddSubgroup.closure (R.positive : Set B.Weight)

def weightGroup : Set B.Weight := {ν | ∀ α ∈ R.positive, R.integral ν α}

/-- The left ideal presenting the Verma module M(ν). -/
def relations (ν : B.Weight) : Submodule D.U D.U :=
  Submodule.span D.U (Set.range fun X : B.b ↦
    D.gen X.val - algebraMap ℂ D.U ((ν - R.rho) (B.pr X)))

abbrev verma (ν : B.Weight) := D.U ⧸ R.relations ν

/-- An actual simple highest weight quotient, with a cyclic generator. -/
def IsSimpleQuotient (ν : B.Weight) (M : Fibre D.U) : Prop :=
  M.Simple ∧ ∃ v : M.V, v ≠ 0 ∧ R.relations ν ≤ PBW.relations M v ∧
    ∀ x, ∃ u, M.d u v = x

/-- Central character in the Harish-Chandra normalization. -/
def CharacterAt (ν : B.Weight) (χ : TypeAPacket.Character D.U) : Prop :=
  ∀ z : Subalgebra.center ℂ D.U, z.val - algebraMap ℂ D.U (χ z) ∈ R.relations ν

/-- A finite-dimensional tensor factor with its actual weights in Q. A
simultaneous triangular basis accommodates nonsplit central Jordan blocks. -/
def WeightsOf (Q : AddSubgroup B.Weight) (M : Fibre D.U) (s : Multiset Q) : Prop :=
  ∃ (n : ℕ) (e : Basis (Fin n) ℂ M.V) (w : Fin n → Q),
    s = Finset.univ.val.map w ∧ ∀ (H : B.h) (i : Fin n),
      M.d (D.gen H.val) (e i) - ((w i).val H) • e i ∈
        Submodule.span ℂ (e '' {j | j < i})

end Flag.Roots

/-- A generalized central character, with the exponent allowed to depend on
the vector. Every product of that many elements of the kernel kills the vector. -/
def Generalized {R : Type} [Ring R] [Algebra ℂ R] (χ : TypeAPacket.Character R)
    (M : Fibre R) : Prop :=
  ∀ v : M.V, ∃ n : ℕ, 0 < n ∧ ∀ l : List (Subalgebra.center ℂ R),
    l.length = n → (∀ z ∈ l, χ z = 0) → M.d (l.map Subtype.val).prod v = 0

/-- A complex-linear isomorphism of differentiated modules. -/
def Equivalent {R : Type} [Ring R] [Algebra ℂ R] (M N : Fibre R) : Prop :=
  ∃ e : M.V ≃ₗ[ℂ] N.V, ∀ r v, e (M.d r v) = N.d r (e v)

/-- Distinguish the compact action in the real simple basis. -/
def HCModule.Equivalent {A : SmoothGroup} {F : RealFormData A D} {S : RealSetting F}
    (X Y : HCModule S) : Prop :=
  ∃ e : X.M.V ≃ₗ[ℂ] Y.M.V, (∀ r v, e (X.M.d r v) = Y.M.d r (e v)) ∧
    ∀ k v, e (X.action k v) = Y.action k (e v)

end BMSZ.Counting.Continuation.AV
