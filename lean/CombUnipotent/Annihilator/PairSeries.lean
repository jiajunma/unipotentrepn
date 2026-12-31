import CombUnipotent.Annihilator.HighestWeight

/-! # Finite composition series of algebraic Harish-Chandra modules

The invariant subspaces, arrows and isomorphisms see every element of the
specified compact group. An exact sequence includes the actual two maps.
A series lists the top quotient first. Its remaining terms form a series
of the actual kernel, including the zero kernel at the last step.
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical

variable {A : SmoothGroup} {D : LieData} {F : RealFormData A D} {S : RealSetting F}

/-- A linear arrow respecting the enveloping algebra and the full compact action. -/
def Respects (X Y : HCModule S) (f : X.M.V →ₗ[ℂ] Y.M.V) : Prop :=
  (∀ r v, f (X.M.d r v) = Y.M.d r (f v)) ∧
    ∀ k v, f (X.action k v) = Y.action k (f v)

/-- A short exact sequence in the category of admissible finitely generated pairs. -/
def Short (U X Y : HCModule S) : Prop :=
  ∃ (j : U.M.V →ₗ[ℂ] X.M.V) (p : X.M.V →ₗ[ℂ] Y.M.V),
    Respects U X j ∧ Respects X Y p ∧ Function.Injective j ∧
    Function.Surjective p ∧ LinearMap.ker p = LinearMap.range j

/-- A finite series of simple quotients, listed from the head down to the socle. -/
inductive Series : HCModule S → List (HCModule S) → Prop
  | nil (X : HCModule S) (h : Subsingleton X.M.V) : Series X []
  | cons {U X Y : HCModule S} {l : List (HCModule S)}
      (e : Short U X Y) (s : Y.Simple) (t : Series U l) : Series X (Y :: l)

variable (I : TwoSidedIdeal D.U) (Z : Subgroup S.K.G) (χ : Z → ℂ)

/-- The ideal and the prescribed action of the subgroup over the identity. -/
def InBlock (X : HCModule S) : Prop :=
  I ≤ X.M.ann ∧ ∀ z : Z, ∀ v, X.action z.val v = χ z • v

/-- A simple object in the specified block and sector. -/
def Member (X : HCModule S) : Prop :=
  X.Simple ∧ InBlock I Z χ X

/-- Bound on finite lists of pairwise inequivalent simple objects. -/
def ListBound (n : ℕ) : Prop :=
  ∀ (m : ℕ) (X : Fin m → HCModule S), (∀ i, Member I Z χ (X i)) →
    (∀ i j, (X i).Equivalent (X j) → i = j) → m ≤ n

/-- Classes of simple pairs under isomorphism with the full compact action. -/
def Classes :=
  Quot (fun X Y : {M : HCModule S // Member I Z χ M} => X.val.Equivalent Y.val)

/-- The class of the actual pair supplied as a representative. -/
def toClass (X : HCModule S) (h : Member I Z χ X) : Classes I Z χ :=
  Quot.mk _ ⟨X, h⟩

end BMSZ.Counting.Continuation.AV.Packet
