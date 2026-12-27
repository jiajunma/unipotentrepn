import CombUnipotent.Cayley.CompactAdjoint
import CombUnipotent.Cayley.Burnside

/-! # No nontrivial normal subgroup of the triple centralizer consists of unipotent operators -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

namespace Levi
open St

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V} {t : Normal C}

def AllUnipotent {G : Subgroup (V ≃ₗ[ℂ] V)} (U : Subgroup G) :=
  ∀ a ∈ U, IsNilpotent (a.val.toLinearMap - 1)

def invariants (U : Subgroup (group t)) : Submodule ℂ V where
  carrier := {x | ∀ a ∈ U, a.val x = x}
  zero_mem' _ _ := map_zero _
  add_mem' hx hy a ha := by rw [map_add,hx a ha,hy a ha]
  smul_mem' c _ hx a ha := by rw [map_smul,hx a ha]

theorem stable_invariants (U : Subgroup (group t)) [h : U.Normal] :
    Stable t (invariants U) := by
  intro a x hx b hb
  have hm : a⁻¹ * b * a ∈ U := by simpa using h.conj_mem _ hb a⁻¹
  have he : a.val.symm (b.val (a.val x)) = x := hx _ hm
  exact (a.val.symm_apply_eq.mp he)

variable {P : Submodule ℂ V}

def restrictRep (U : Subgroup (group t)) (h : Stable t P) : Representation ℂ U P where
  toFun g := g.val.val.toLinearMap.restrict (fun {x} hx ↦ h g.val x hx)
  map_one' := LinearMap.ext fun _ ↦ Subtype.ext rfl
  map_mul' _ _ := LinearMap.ext fun _ ↦ Subtype.ext rfl

variable [FiniteDimensional ℂ V]

theorem exists_fixed {U : Subgroup (group t)} (hu : AllUnipotent U)
    (h : Stable t P) (hp : P ≠ ⊥) : ∃ x ∈ P, x ∈ invariants U ∧ x ≠ 0 := by
  have : Nontrivial P := Submodule.nontrivial_iff_ne_bot.mpr hp
  have hn (g : U) : IsNilpotent (restrictRep U h g - 1) :=
    Unipotent.transfer P.subtype P.subtype_injective (fun _ ↦ rfl) (hu g.val g.prop)
  obtain ⟨x,hx,he⟩ := Unipotent.fixed _ hn
  exact ⟨x.val,x.prop,fun g hg ↦ congrArg Subtype.val (he ⟨g,hg⟩),
    fun hz ↦ hx (Subtype.ext hz)⟩

theorem reductive {U : Subgroup (group t)} [U.Normal] (hu : AllUnipotent U) : U = ⊥ := by
  have hp : complement C (invariants U) = ⊥ := by
    by_contra he
    obtain ⟨x,hx,hy,hn⟩ := exists_fixed hu (stable_invariants U).complement he
    exact hn (trivial_intersection hy hx)
  have ht := top_of_complement hp
  apply bot_unique
  intro a ha
  apply Subgroup.mem_bot.mpr
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  have hx : x ∈ invariants U := by rw [ht]; trivial
  exact hx a ha

end Levi

end BMSZ.Cayley
