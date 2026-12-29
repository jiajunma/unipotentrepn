import CombUnipotent.AC.ReesInvariant
import CombUnipotent.AC.ReesMembership

/-! # The induced parameter after removing all power torsion
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {R M : Type} [Ring R] [AddCommGroup M] [Module R M] (f : End R M)

/-- The submodule killed locally by a power of the parameter. -/
def torsion : Submodule R M := saturation f ⊥

theorem torsion_iff (x : M) :
    x ∈ torsion f ↔ ∃ n : ℕ, (f ^ n) x = 0 := by
  simpa only [torsion, Submodule.mem_bot] using
    saturation_mem f ⊥ (by simp) x

/-- Multiplication by the parameter on the lattice with its torsion removed. -/
def clean : End R (M ⧸ torsion f) :=
  (torsion f).mapQ (torsion f) f (saturation_stable f ⊥ (by simp))

theorem clean_injective : Function.Injective (clean f) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro y
  obtain ⟨x, rfl⟩ := (torsion f).mkQ_surjective y
  change (torsion f).mkQ (f x) = 0 → (torsion f).mkQ x = 0
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, torsion_iff,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, torsion_iff]
  rintro ⟨n, hn⟩
  refine ⟨n+1, ?_⟩
  rw [pow_succ, mul_apply_eq_comp]
  exact hn

end BMSZ.AC.Rees
