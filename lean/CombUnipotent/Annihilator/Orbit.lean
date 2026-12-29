import CombUnipotent.Annihilator.ActualProjection
import CombUnipotent.Annihilator.Foundations

/-!
# Nilpotent orbits and orbital varieties on the coadjoint space

The nilpotent condition is the null cone condition, so the linear form
also vanishes on the centre. We use closures of orbital varieties to
take coordinate rings. All closures in this file are polynomial closures.
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module MvPolynomial
open scoped Classical

namespace DualSpace
variable {E : Type} [AddCommGroup E] [Module ℂ E] {S T : Set (Dual ℂ E)}

def Vanishes (S : Set (Dual ℂ E)) (p : MvPolynomial E ℂ) : Prop :=
  ∀ ξ ∈ S, eval ξ p = 0

def Irreducible (S : Set (Dual ℂ E)) : Prop :=
  S.Nonempty ∧ ∀ p q, Vanishes S (p*q) → Vanishes S p ∨ Vanishes S q

theorem closure_mono (e : S ⊆ T) : closure S ⊆ closure T :=
  fun _ hx p hp ↦ hx p (fun ξ hξ ↦ hp ξ (e hξ))

theorem closure_closure (S : Set (Dual ℂ E)) : closure (closure S) = closure S :=
  Set.Subset.antisymm (fun _ hx p hp ↦ hx p (fun _ h ↦ h p hp)) (subset_closure _)

end DualSpace

namespace LieData

variable (D : LieData)

/-- Taking pullbacks by all elements also includes the inverse actions. -/
def coadjoint (ξ : Dual ℂ D.L) : Set (Dual ℂ D.L) :=
  {η | ∃ f, D.Inner f ∧ ξ.comp f = η}

theorem self_mem_coadjoint (ξ : Dual ℂ D.L) : ξ ∈ D.coadjoint ξ :=
  ⟨1,⟨[],by simp,by simp⟩,rfl⟩

/-- An orbit with zero in its Zariski closure. -/
structure Orbit (D : LieData) where
  carrier : Set (Dual ℂ D.L)
  orbit : ∃ ξ, D.coadjoint ξ = carrier
  nil : 0 ∈ closure carrier

namespace Orbit
variable {D} (O : D.Orbit)

def variety := closure O.carrier

def dimension := DualSpace.dim O.variety

def half := O.dimension / 2

theorem closed : closure O.variety = O.variety := DualSpace.closure_closure _

theorem nonempty : O.carrier.Nonempty := by
  obtain ⟨ξ,hξ⟩ := O.orbit
  exact ⟨ξ,hξ ▸ D.self_mem_coadjoint ξ⟩

theorem mono (T : D.Orbit) (h : O.variety ⊆ T.variety) : O.dimension ≤ T.dimension :=
  DualSpace.dim_mono h

end Orbit
end LieData

namespace Flag
variable {D : LieData} (B : Flag D)

def orthogonal : Set (Dual ℂ D.L) := {ξ | ∀ x ∈ B.b, ξ x = 0}

def slice (O : D.Orbit) := O.variety ∩ B.orthogonal

/-- Top dimensional closed irreducible pieces of the orbital slice.
The Lagrangian dimension theorem identifies these with orbital closures. -/
def Orbital (O : D.Orbit) (X : Set (Dual ℂ D.L)) : Prop :=
  X ⊆ B.slice O ∧ closure X = X ∧ DualSpace.Irreducible X ∧ DualSpace.dim X = O.half

end Flag
end BMSZ.Counting.Continuation.AV
