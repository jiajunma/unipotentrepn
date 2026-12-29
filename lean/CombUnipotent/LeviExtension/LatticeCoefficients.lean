import CombUnipotent.LeviExtension.LatticeFibre

/-! # The coefficient ring on the line through the prescribed parameter -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open BMSZ.AC BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open Module

variable {V G X : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X] {Q : ClassicalSpace V} {s : Cover G Q} {M : HC s X}

namespace ParameterLattice

/-- Scalar structure on the axis. In the local polynomial ring, subtract
the value at the chosen point and divide the remainder by the parameter.
Only this one-step residue property is needed. -/
structure Axis (L : ParameterLattice M) (R : Type) [CommRing R] [Module R X] where
  closed : ∀ (r : R) x, x ∈ L.A → r • x ∈ L.A
  parameter : ∀ (r : R) x, L.z (r • x) = r • L.z x
  residue : ∀ r : R, ∃ (c : ℂ) (t : R), ∀ x : X, r • x = c • x + L.z (t • x)

namespace Axis

variable {L : ParameterLattice M} {R : Type} [CommRing R] [Module R X] (D : L.Axis R)

def lattice : Submodule R X where
  carrier := L.A
  zero_mem' := L.A.zero_mem
  add_mem' := L.A.add_mem
  smul_mem' := D.closed

/-- Extend the quotient map to the vector space. Its values away from
the smaller lattice do not enter the finite-dimensional bound. -/
theorem extension :
    ∃ q : X →ₗ[ℂ] (L.A ⧸ L.restricted.range),
    ∀ a : L.A, q a.val = L.restricted.range.mkQ a := by
  obtain ⟨j,hj⟩ := L.A.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr L.A.subtype_injective)
  exact ⟨L.restricted.range.mkQ.comp j,fun a ↦
    congrArg L.restricted.range.mkQ (DFunLike.congr_fun hj a)⟩

variable {q : X →ₗ[ℂ] (L.A ⧸ L.restricted.range)}
  (hq : ∀ a : L.A, q a.val = L.restricted.range.mkQ a)

include D hq in
theorem scalar_at_zero (r : R) :
    ∃ c : ℂ, ∀ x ∈ L.A, q (r • x) = c • q x := by
  obtain ⟨c,t,h⟩ := D.residue r
  refine ⟨c,fun x hx ↦ ?_⟩
  let a : L.A := ⟨t • x,D.closed t x hx⟩
  have hz : q (L.z (t • x)) = 0 :=
    (hq (L.restricted a)).trans
      ((L.in_auxiliary_kernel _).mpr ⟨a,rfl⟩)
  rw [h,map_add,map_smul,hz,add_zero]

include D hq in
theorem image_finite [IsNoetherianRing R] (U : Submodule R X) (hu : U.FG) :
    ∃ S : Submodule ℂ (L.A ⧸ L.restricted.range), FiniteDimensional ℂ S ∧
      ∀ x ∈ L.A, x ∈ U → q x ∈ S := by
  have : Module.Finite R U := Module.Finite.iff_fg.mpr hu
  have hfg : (U ⊓ D.lattice).FG :=
    isNoetherian_submodule_left.mp (inferInstance : IsNoetherian R U) _
  obtain ⟨t,ht⟩ := hfg
  let S := Submodule.span ℂ (q '' (t : Set X))
  refine ⟨S,FiniteDimensional.span_of_finite ℂ (t.finite_toSet.image q),?_⟩
  let W : Submodule R X :=
    { carrier := {x | x ∈ L.A ∧ q x ∈ S}
      zero_mem' := ⟨L.A.zero_mem,by rw [map_zero]; exact S.zero_mem⟩
      add_mem' := by
        intro x y hx hy
        refine ⟨L.A.add_mem hx.1 hy.1,?_⟩
        rw [map_add]
        exact S.add_mem hx.2 hy.2
      smul_mem' := by
        intro r x hx
        obtain ⟨c,e⟩ := D.scalar_at_zero hq r
        refine ⟨D.closed r x hx.1,?_⟩
        rw [e x hx.1]
        exact S.smul_mem c hx.2 }
  have hp : U ⊓ D.lattice ≤ W := by
    rw [← ht,Submodule.span_le]
    intro x hx
    have he : x ∈ U ⊓ D.lattice := ht ▸ Submodule.subset_span (R := R) hx
    exact ⟨he.2,Submodule.subset_span ⟨x,hx,rfl⟩⟩
  exact fun _ hx hu ↦ (hp ⟨hu,hx⟩).2

end Axis
end ParameterLattice
end BMSZ.Theory.LeviExtension
