import CombUnipotent.LeviExtension.MeanLevi
import CombUnipotent.LeviExtension.MeanRelation

/-! # Orbit coefficients in a relation among covariant regular functions -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)

open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit
variable {G N ι : Type} [Group G] {s : Cover G Q}
  [AddCommGroup N] [Module ℂ N]

/-- A finite relation with regular coefficients can be written using
only orbit coefficients. Covariance on the compact real part suffices. -/
theorem covariant_relation (hs : ClassicalCover s) {H : Subgroup G}
    (hl : levi s E ⊓ s.realCompact ≤ H)
    (D : H → End ℂ N) (hi : ∀ h, Function.Injective (D h))
    (x : G → N) (hx : ∀ k (h : H), x (k * h.val) = D h (x k))
    (T : Finset ι) (b : ι → G → ℂ) (hb : ∀ i ∈ T, b i ∈ CoverRing.ring s)
    (y : ι → G → N) (hy : ∀ i ∈ T, ∀ k (h : H), y i (k * h.val) = D h (y i k))
    (he : ∀ k, x k = ∑ i ∈ T, b i k • y i k) :
    ∃ p : ι → G → ℂ, (∀ i ∈ T, p i ∈ orbitAlgebra s (grading hE)) ∧
      ∀ k, x k = ∑ i ∈ T, p i k • y i k := by
  obtain ⟨R,hR,ha⟩ := levi_mean hE hs hl
  exact ⟨fun i ↦ averaged R (b i),fun i h ↦ ha _ (hb i h),
    replace_coefficients R hR D hi x hx T b y hy he⟩

end BMSZ.Theory.LeviExtension.CompactBase
