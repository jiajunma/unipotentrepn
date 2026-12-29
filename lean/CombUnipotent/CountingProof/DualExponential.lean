import CombUnipotent.CountingProof.DualSignQuotient
import CombUnipotent.CountingProof.DualExpTransport

/-! # The exponential in every group of Counting, Section 2.3

Take the ordinary endomorphism exponential in the standard
representation and project to the central quotient. An eigenbasis
diagonalizes the ordinary lift. In the quotient two lifts agree
exactly up to the single common sign allowed by the table.
-/

noncomputable section

namespace BMSZ.Counting.DualGroup
open Module

open Roots
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {f : Family}
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
variable {D : Model n f V} {D' : Model n f W}

def expLift {D : Model n f V} (X : lie D) : linearGroup D :=
  ⟨linearExp X.val, linearExp_mem D X.property⟩

def exponential {D : Model n f V} (X : lie D) : group D :=
  quotient D (expLift X)

theorem exponential_eq_iff (X Y : lie D) :
    exponential X = exponential Y ↔
      (∀ v, linearExp X.val v = linearExp Y.val v) ∨
      (f = .cover ∧ ∀ v, linearExp X.val v = -(linearExp Y.val v)) := by
  rw [exponential, exponential, quotient_eq_iff]
  refine or_congr ⟨?_, fun h ↦ Subtype.ext (LinearEquiv.ext h)⟩ Iff.rfl
  intro h v
  exact DFunLike.congr_fun (congrArg Subtype.val h) v

theorem exponential_zero (D : Model n f V) : exponential (0 : lie D) = 1 := by
  have he : expLift (0 : lie D) = 1 := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    exact DFunLike.congr_fun operator_zero x
  rw [exponential, he, map_one]

theorem exponential_commuting (X Y : lie D) (h : Commute X.val Y.val) :
    exponential (X+Y) = exponential X * exponential Y := by
  have he : expLift (X+Y) = expLift X * expLift Y :=
    Subtype.ext (LinearEquiv.ext fun x ↦ DFunLike.congr_fun (operator_add h) x)
  rw [exponential, he, map_mul]
  rfl

theorem exponential_basis {ι : Type*} (X : lie D) (b : Basis ι ℂ V)
    (c : ι → ℂ) (h : ∀ i, X.val (b i) = c i • b i) :
    ∃ g : linearGroup D, quotient D g = exponential X ∧
      ∀ i, g.val (b i) = Complex.exp (c i) • b i :=
  ⟨expLift X, rfl, linearExp_basis b c h⟩

theorem exponential_intertwine (X : lie D) (Y : lie D') (u : V ≃ₗ[ℂ] W)
    (h : ∀ x, u (X.val x) = Y.val (u x)) :
    (expLift X).val.trans u = u.trans (expLift Y).val :=
  linearExp_equiv u h

end BMSZ.Counting.DualGroup
