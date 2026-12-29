import CombUnipotent.CountingProof.DualEquivariance
import CombUnipotent.CountingProof.DualTriple
import CombUnipotent.Orbit.JordanSimilarity

/-! # Adjoint orbits in the dual group

The action by change of coordinates descends through the quotient
because scalar signs act trivially by conjugation. Each group
element acts by a Lie algebra automorphism on the actual Lie
subalgebra. The power ranks and positive row data are constant
on these orbits.
-/

noncomputable section

namespace BMSZ.Counting.DualGroup
open Module

open Roots BMSZ.Orbit Diagonal
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {f : Family}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable {D : Model n f V} {xs : DualPart}

def inner (g : linearGroup D) : lie D ≃ₗ⁅ℂ⁆ lie D :=
  changeLie (e := g.val) (D := D) (D' := D) g.property.1

theorem inner_apply (g : linearGroup D) (X : lie D) (x : V) :
    (inner g X).val (g.val x) = g.val (X.val x) :=
  changeLie_apply (e := g.val) (D := D) (D' := D) g.property.1 X x

def adjointLift (D : Model n f V) : linearGroup D →* Equiv.Perm (lie D) where
  toFun g := (inner g).toLinearEquiv.toEquiv
  map_one' := by
    apply Equiv.ext
    intro X
    exact Subtype.ext (LinearMap.ext (inner_apply 1 X))
  map_mul' g k := by
    apply Equiv.ext
    intro X
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    obtain ⟨v, rfl⟩ := (g * k).val.surjective x
    change (inner (g*k) X).val ((g*k).val v) = (inner g (inner k X)).val (g.val (k.val v))
    rw [inner_apply, inner_apply, inner_apply]
    rfl

theorem signs_kernel (D : Model n f V) : signs D ≤ (adjointLift D).ker := by
  rintro g (rfl|⟨_, hg⟩)
  · exact Subgroup.one_mem _
  apply MonoidHom.mem_ker.mpr
  apply Equiv.ext
  intro X
  apply Subtype.ext
  apply LinearMap.ext
  intro v
  have h := inner_apply g X v
  rw [hg, hg, map_neg, neg_inj] at h
  exact h

def adjoint (D : Model n f V) : group D →* Equiv.Perm (lie D) :=
  QuotientGroup.lift (signs D) (adjointLift D) (signs_kernel D)

theorem adjoint_quotient (g : linearGroup D) (X : lie D) :
    adjoint D (quotient D g) X = inner g X := rfl

theorem adjoint_lie (g : group D) :
    ∃ e : lie D ≃ₗ⁅ℂ⁆ lie D, ∀ X, adjoint D g X = e X := by
  obtain ⟨k, rfl⟩ := quotient_onto D g
  exact ⟨inner k, fun X ↦ adjoint_quotient k X⟩

def Conjugate (X Y : lie D) : Prop := ∃ g : group D, adjoint D g X = Y

theorem Conjugate.ranks {X Y : lie D} (h : Conjugate X Y) (r : ℕ) :
    powerRank X.val r = powerRank Y.val r := by
  obtain ⟨g, rfl⟩ := h
  obtain ⟨k, rfl⟩ := quotient_onto D g
  rw [adjoint_quotient]
  exact Jordan.ranks_of_similar (f := k.val) (inner_apply k X) r

theorem Rows.conjugate {X Y : lie D} (h : Rows X xs) (e : Conjugate X Y) :
    Rows Y xs := ⟨h.sorted, h.positive, fun r ↦ (e.ranks r).symm.trans (h.ranks r)⟩

end BMSZ.Counting.DualGroup
