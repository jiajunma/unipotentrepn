import CombUnipotent.Cayley.Commutator
import Mathlib.GroupTheory.SemidirectProduct

/-! # Semidirect product of the stabilizer and a concrete bound on its unipotent kernel -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

namespace Levi
open St

open Moment.Mode
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V} {t : Normal C}
variable [FiniteDimensional ℂ V]

abbrev kernel (t : Normal C) := (projection t).ker

theorem kernel_iff (a : Central t) :
    a ∈ kernel t ↔ a.val.toLinearMap - 1 ∈ range (delta t.X t.X) := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro h
    have he := projects a
    rw [h] at he
    exact he
  · intro h
    exact (projects a).unique (v := 1) h

theorem bound {l : ℕ} (hl : t.X ^ l = 0) {a : Central t} (ha : a ∈ kernel t) :
    (a.val.toLinearMap - 1) ^ (l*l) = 0 :=
  nilpotent (by rw [map_sub,delta_central,delta_one,sub_zero]) ((kernel_iff a).mp ha) hl

theorem unipotent {a : Central t} (ha : a ∈ kernel t) :
    IsNilpotent (a.val.toLinearMap - 1) := by
  obtain ⟨l,hl⟩ := t.nilpotent
  exact ⟨l*l,bound hl ha⟩

def conjugation (t : Normal C) : group t →* MulAut (kernel t) :=
  MulAut.conjNormal.comp (sectionMap t)

def multiply (t : Normal C) : SemidirectProduct (kernel t) (group t) (conjugation t) →*
    Central t :=
  SemidirectProduct.lift (kernel t).subtype (sectionMap t) (fun _ ↦ rfl)

theorem multiply_eq (x : SemidirectProduct (kernel t) (group t) (conjugation t)) :
    multiply t x = x.left.val * sectionMap t x.right := rfl

theorem right (x : SemidirectProduct (kernel t) (group t) (conjugation t)) :
    projection t (multiply t x) = x.right := by
  rw [multiply_eq,map_mul,MonoidHom.mem_ker.mp x.left.prop,retract,one_mul]

theorem bijective (t : Normal C) : Function.Bijective (multiply t) := by
  constructor
  · intro x y h
    have he := congrArg (projection t) h
    rw [right,right] at he
    rw [multiply_eq,multiply_eq,he] at h
    exact SemidirectProduct.ext (Subtype.ext (mul_right_cancel h)) he
  · intro a
    have hk : a * (sectionMap t (projection t a))⁻¹ ∈ kernel t := by
      rw [MonoidHom.mem_ker,map_mul,map_inv,retract,mul_inv_cancel]
    exact ⟨⟨⟨_,hk⟩,projection t a⟩,mul_inv_cancel_right _ _⟩

def semidirect (t : Normal C) :
    SemidirectProduct (kernel t) (group t) (conjugation t) ≃* Central t :=
  MulEquiv.ofBijective (multiply t) (bijective t)

end Levi

end BMSZ.Cayley
