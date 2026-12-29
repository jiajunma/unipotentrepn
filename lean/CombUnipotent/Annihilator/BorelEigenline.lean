import CombUnipotent.Annihilator.AmbientTrace

/-!
# Eigenlines modulo a solvable subalgebra

Restrict the quotient map to an invariant submodule containing
a vector outside the subalgebra. The denominator is its intersection
with the subalgebra.
-/

open scoped Classical

namespace BMSZ.Counting.Continuation.AV

theorem eigenline_mod_borel {L : Type} [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] (b : LieSubalgebra ℂ L) [LieAlgebra.IsSolvable b]
    (U : LieSubmodule ℂ b L)
    (hne : ∃ x ∈ U, x ∉ b) :
    ∃ x ∈ U, x ∉ b ∧ ∀ y : b, ∃ a : ℂ, ⁅y.val, x⁆ - a • x ∈ b := by
  let N : LieSubmodule ℂ b U :=
    { carrier := {u : U | u.val ∈ b}
      zero_mem' := b.zero_mem
      add_mem' := fun hu hv => b.add_mem hu hv
      smul_mem' := fun a _ hu => b.smul_mem a hu
      lie_mem := fun {y u} hu => b.lie_mem' y.property hu }
  let : FiniteDimensional ℂ U :=
    inferInstanceAs (FiniteDimensional ℂ U.toSubmodule)
  let : FiniteDimensional ℂ (U ⧸ N) :=
    inferInstanceAs (FiniteDimensional ℂ (U ⧸ N.toSubmodule))
  let : Nontrivial (U ⧸ N) := by
    obtain ⟨x, hx, hxb⟩ := hne
    refine nontrivial_of_ne (LieSubmodule.Quotient.mk' N ⟨x, hx⟩) 0 ?_
    exact fun h => hxb ((LieSubmodule.Quotient.mk_eq_zero N).mp h)
  obtain ⟨χ, hχ⟩ :=
    LieModule.exists_nontrivial_weightSpace_of_isSolvable ℂ b (U ⧸ N)
  let := hχ
  obtain ⟨⟨v, hv⟩, hv0⟩ := exists_ne (0 : LieModule.weightSpace (U ⧸ N) χ)
  have hvne : v ≠ 0 := fun h => hv0 (Subtype.ext h)
  obtain ⟨u, rfl⟩ := LieSubmodule.Quotient.surjective_mk' N v
  refine ⟨u.val, u.property, fun hu => hvne ((LieSubmodule.Quotient.mk_eq_zero N).mpr hu), ?_⟩
  intro y
  refine ⟨χ y, ?_⟩
  change ⁅y, u⁆ - χ y • u ∈ N
  apply (LieSubmodule.Quotient.mk_eq_zero N).mp
  rw [map_sub, map_smul, sub_eq_zero]
  exact (LieModule.mem_weightSpace χ _).mp hv y

end BMSZ.Counting.Continuation.AV
