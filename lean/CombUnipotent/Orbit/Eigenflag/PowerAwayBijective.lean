import CombUnipotent.Orbit.Eigenflag.ProductIdeal
import CombUnipotent.Orbit.Eigenflag.DifferenceAtFixed
import CombUnipotent.Orbit.Eigenflag.DifferenceAtMoved
import CombUnipotent.Orbit.Eigenflag.UniformPower

/-! # Inverting a parameter with power torsion on both sides -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
variable {A B : Type*} [CommRing A] [CommRing B] {ι : Type*}

/-- Power bounds on the kernel and cokernel give an isomorphism after localization. -/
theorem power_away_bijective {f : A →+* B} {s : A} {n m : ℕ} (hf : power_bound f s n) (hk : ∀ a, f a = 0 → s ^ m * a = 0) :
  Function.Bijective (Localization.awayMap f s) := by
  constructor
  · exact Localization.awayMap_injective_iff.mpr fun a ha ↦ ⟨m, hk a ha⟩
  · apply Localization.awayMap_surjective_iff.mpr
    intro b
    obtain ⟨a, ha⟩ := hf b
    exact ⟨a, n, ha⟩

end BMSZ.Orbit.Eigenflag
