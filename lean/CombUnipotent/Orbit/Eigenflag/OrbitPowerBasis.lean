import CombUnipotent.Orbit.Eigenflag.LayerBasis
import Mathlib.RingTheory.Ideal.Operations

/-! # Successive powers over the completed orbit coordinates -/

noncomputable section
namespace BMSZ.Orbit.Eigenflag
open Module

variable (R : Type*) {A : Type*} (M : Type*) [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M] (J : Ideal A)

/-- Keep the action of the orbit ring while forming powers in the ambient ring. -/
def orbit_power (i : ℕ) : Submodule R M :=
  ((J ^ i) • (⊤ : Submodule A M)).restrictScalars R

theorem orbit_power_basis (n : ℕ) (d : ℕ → ℕ)
    (hz : J ^ n • (⊤ : Submodule A M) = ⊥)
    (b : ∀ i < n, Nonempty (Basis (Fin (d i)) R
      (orbit_power R M J i ⧸
        (orbit_power R M J (i+1)).comap (orbit_power R M J i).subtype))) :
    Nonempty (Basis (Fin (∑ i ∈ Finset.range n, d i)) R M) := by
  have h (i : ℕ) (_ : i < n) : orbit_power R M J (i+1) ≤ orbit_power R M J i :=
    show J ^ (i+1) • (⊤ : Submodule A M) ≤ J ^ i • (⊤ : Submodule A M) from
      Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.le_succ i))
  have h0 : orbit_power R M J 0 = ⊤ := by
    rw [orbit_power,pow_zero,Ideal.one_eq_top,Submodule.top_smul,Submodule.restrictScalars_top]
  have hn : orbit_power R M J n = ⊥ := by
    rw [orbit_power,hz,Submodule.restrictScalars_bot]
  have l := filtered_basis (orbit_power R M J) d n h hn b
  rw [h0] at l
  obtain ⟨a⟩ := l
  exact ⟨a.map Submodule.topEquiv⟩

end BMSZ.Orbit.Eigenflag
