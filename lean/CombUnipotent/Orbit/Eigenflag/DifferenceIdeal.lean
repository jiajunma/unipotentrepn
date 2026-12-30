import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Ring.Pi

/-! # The ideal of the fixed locus of an affine endomorphism -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

variable {A B : Type*} [CommRing A] [CommRing B] {ι : Type*}
  {e : A →+* A} {u : B →+* B}

/-- Equations for the scheme of fixed points, including nilpotents. -/
def difference_ideal (e : A →+* A) : Ideal A :=
  Ideal.span (Set.range fun x ↦ x - e x)

theorem difference_mem (e : A →+* A) (x : A) : x - e x ∈ difference_ideal e :=
  Ideal.subset_span (Set.mem_range_self x)

theorem difference_le {I : Ideal A} :
    difference_ideal e ≤ I ↔ ∀ x, x - e x ∈ I := by
  refine ⟨fun h x ↦ h (difference_mem e x),fun h ↦ Ideal.span_le.mpr ?_⟩
  rintro _ ⟨x,rfl⟩
  exact h x

theorem difference_le_ker (f : A →+* B) :
    difference_ideal e ≤ RingHom.ker f ↔ ∀ x, f (e x) = f x := by
  simp only [difference_le,RingHom.mem_ker,map_sub,sub_eq_zero]
  exact forall_congr' fun _ ↦ eq_comm

theorem difference_comap {f : A →+* B} (h : ∀ x, f (e x) = u (f x)) :
    difference_ideal e ≤ (difference_ideal u).comap f := by
  apply difference_le.mpr
  intro x
  change f (x - e x) ∈ difference_ideal u
  rw [map_sub,h]
  exact difference_mem _ _

/-- The action on a product, written contravariantly on the factors. -/
def product_action (π : Equiv.Perm ι) (u : B →+* B) : (ι → B) →+* (ι → B) :=
  RingHom.pi fun i ↦ u.comp (Pi.evalRingHom _ (π i))

theorem product_action_apply (π : Equiv.Perm ι) (u : B →+* B) (x : ι → B) (i : ι) :
    product_action π u x i = u (x (π i)) := rfl

end BMSZ.Orbit.Eigenflag
