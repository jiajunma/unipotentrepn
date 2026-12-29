import CombUnipotent.AC.HCQuotient
import CombUnipotent.AC.ReesChains

/-! # A central parameter on a stable lattice and its two special fibres -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open BMSZ.AC BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open Module

variable {V G X : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X] {Q : ClassicalSpace V} {s : Cover G Q} {M : HC s X}

/-- The inducing family on the axis at the chosen parameter.
The sublattice is allowed to have smaller image at zero. -/
structure ParameterLattice (M : HC s X) where
  A : Submodule ℂ X
  invariant : M.Invariant A
  z : End ℂ X
  regular : Function.Injective z
  central : HC.Respects M M z
  stable : ∀ x ∈ A, z x ∈ A

namespace ParameterLattice

variable (L : ParameterLattice M)

def restricted : End ℂ L.A := L.z.restrict L.stable

theorem restricted_respects :
    HC.Respects (HC.sub L.invariant) (HC.sub L.invariant) L.restricted :=
  ⟨fun g x ↦ Subtype.ext (L.central.compact g x.val),
    fun a x ↦ Subtype.ext (L.central.lie a x.val)⟩

/-- The auxiliary fibre, retaining a possible kernel over the ambient fibre. -/
def auxiliary := HC.quotient L.restricted_respects.range

/-- The full inducing module at the specified parameter. -/
def fibre := HC.quotient L.central.range

theorem power_respects (n : ℕ) : HC.Respects M M (L.z ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact ⟨fun _ _ ↦ rfl,fun _ _ ↦ rfl⟩
  | succ n ih =>
    rw [pow_succ',Module.End.mul_eq_comp]
    exact ⟨fun g x ↦ (congrArg L.z (ih.compact g x)).trans (L.central.compact g _),
      fun a x ↦ (congrArg L.z (ih.lie a x)).trans (L.central.lie a _)⟩

theorem in_auxiliary_kernel (a : L.A) :
    L.restricted.range.mkQ a = 0 ↔ ∃ b : L.A, L.z b.val = a.val := by
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact ⟨fun ⟨b,e⟩ ↦ ⟨b,congrArg Subtype.val e⟩,fun ⟨b,e⟩ ↦ ⟨b,Subtype.ext e⟩⟩

theorem clear_mono : Monotone (fun n : ℕ ↦ L.A.comap (L.z ^ n)) :=
  Rees.preimages_mono L.z L.A L.stable

end ParameterLattice
end BMSZ.Theory.LeviExtension
