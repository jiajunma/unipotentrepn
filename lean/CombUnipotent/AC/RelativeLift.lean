import CombUnipotent.AC.GraphRelations
import CombUnipotent.AC.CompactDifferences
import Mathlib.LinearAlgebra.Finsupp.Pi

/-! # Coefficients of lifted relations and their reductions -/

noncomputable section
namespace BMSZ.AC.Relative
open Module Compact Graph
open scoped Classical

variable {I G k U V : Type} [CommRing k]
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]

/-- Act on all coefficients of a finite family. -/
abbrev tuple (I : Type) (f : U →ₗ[k] V) : (I →₀ U) →ₗ[k] (I →₀ V) :=
  Finsupp.mapRange.linearMap f

theorem tuple_single (f : U →ₗ[k] V) (i : I) (u : U) :
    tuple I f (Finsupp.single i u) = Finsupp.single i (f u) :=
  by simp [tuple]

theorem tuple_first {X : I → End k U} {D : I → End k V}
    {f : U →ₗ[k] V} (h : ∀ i u, f (X i u) = D i (f u)) (z : I →₀ U) :
    f (first X z) = first D (tuple I f z) := by
  induction z using Finsupp.induction_linear with
  | zero => rw [map_zero,map_zero,map_zero,map_zero]
  | add _ _ h₁ h₂ => rw [map_add,map_add,map_add,map_add,h₁,h₂]
  | single i u => rw [first_single,tuple_single,first_single,h]

theorem tuple_onto {f : U →ₗ[k] V} (hf : Function.Surjective f) :
    Function.Surjective (tuple I f) := by
  intro w
  induction w using Finsupp.induction_linear with
  | zero => exact ⟨_,map_zero _⟩
  | add _ _ h₁ h₂ =>
    obtain ⟨a,rfl⟩ := h₁
    obtain ⟨b,rfl⟩ := h₂
    exact ⟨a+b,map_add _ _ _⟩
  | single i v =>
    obtain ⟨u,rfl⟩ := hf v
    exact ⟨_,tuple_single f i u⟩

theorem tuple_divide {t : End k U} {p : U →ₗ[k] V} (ht : Function.Injective t)
    (h : p.ker = t.range) (w : I →₀ U) (hw : tuple I p w = 0) :
    ∃ z, tuple I t z = w := by
  change w ∈ (tuple I t).range
  rw [tuple,Finsupp.range_mapRange_linearMap _ (LinearMap.ker_eq_bot.mpr ht),← h,
    ← Finsupp.ker_mapRange]
  exact LinearMap.mem_ker.mpr hw

/-- A presentation on representatives. Compact errors are kept separate
from the noncompact relations, including after reduction. -/
structure Presentation (a : G → End k U) (b : G → End k V)
    (t : End k U) (p : U →ₗ[k] V) (X : I → End k U) (D : I → End k V) : Prop where
  inj : Function.Injective t
  onto : Function.Surjective p
  exact : p.ker = t.range
  shift : ∀ g u, t (a g u) = a g (t u)
  reduce : ∀ g u, p (a g u) = b g (p u)
  move : ∀ i u, t (X i u) = X i (t u)
  symbol : ∀ i u, p (X i u) = D i (p u)
  above : Strict a
  below : Strict b
  cov : Stable a (first X).range
  bracket : ∀ i j u, X i (X j u) - X j (X i u) ∈ delta a

/-- One lift is enough. There are no commutation conditions involving
two different denominators. -/
structure Lift (a : G → End k U) (t : End k U) (p : U →ₗ[k] V) (X : I → End k U)
    (Q : End k U) (P : End k V) : Prop where
  compact : ∀ g u, Q (a g u) = a g (Q u)
  shift : ∀ u, Q (t u) = t (Q u)
  reduce : ∀ u, p (Q u) = P (p u)
  move : ∀ i u, Q (X i u) = X i (Q u)

/-- Degree-one exactness after clearing a possibly cycle-dependent power. -/
def Clears (D : I → End k V) (P : End k V) : Prop :=
  ∀ w, first D w = 0 → ∃ n : ℕ, tuple I (P ^ n) w ∈ (second D).range

/-- The space of reductions of tuples whose boundary is a compact difference. -/
def correction (a : G → End k U) (p : U →ₗ[k] V) (X : I → End k U) :
    Submodule k (I →₀ V) :=
  ((delta a).comap (first X)).map (tuple I p)

/-- The full relation space at either level. -/
def relations (a : G → End k U) (X : I → End k U) : Submodule k U :=
  (first X).range ⊔ delta a

end BMSZ.AC.Relative
