import CombUnipotent.LeviExtension.PencilOrbitRealization
import CombUnipotent.LeviExtension.WittPunctured

/-! # Specialize the pencil realization to the swapping domain endomorphism -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Jordan ClassicalSpace
open BMSZ.Orbit.Isotropic BMSZ.Theory.LeviExtension.CompactBase
open BMSZ.ClassicalSpace.PolarOrbit
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ U] [FiniteDimensional ℂ W] {J : End ℂ V}
    (F : ((U × U) × W) ≃ₗ[ℂ] V) (D : End ℂ U) (R : End ℂ W)
    (l : V ≃ₗ[ℂ] V) (N : End ℂ W) {X : End ℂ V}
    {Y : End ℂ V} {G : Type} [Group G] (s : Cover G Q)
    (L : ((U × U) × W) ≃ₗ[ℂ] V) (z : ℂ)

/-- Specialize the pencil realization to the swapping domain endomorphism. -/
theorem pencil_orbit_chart {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ U] [FiniteDimensional ℂ W] {J : End ℂ V}
    (F : ((U × U) × W) ≃ₗ[ℂ] V) (D : End ℂ U) (R : End ℂ W) (N : End ℂ W)
    {X : End ℂ V} {Y : End ℂ V} (L : ((U × U) × W) ≃ₗ[ℂ] V) (z : ℂ)
    (hx : X ∈ Q.p) (hy : Y ∈ Q.p) (hJ : J ∈ Q.p)
    (h : ∀ (a b : U) (w : W), X (F ((a, b), w)) = F ((a, -b), N w))
    (hj : ∀ (a b : U) (w : W), J (F ((a, b), w)) = F ((a, -b), 0))
    (hz : ∀ (a b : U) (w : W), Y (L ((a, b), w)) = L ((z • a, (-z) • b), N w))
    (hs : ∀ (a b : U) (w : W), Q.S (F ((a, b), w)) = F ((D b, D a), R w))
    (ht : ∀ (a b : U) (w : W), Q.S (L ((a, b), w)) = L ((D b, D a), R w)) :
    ∃ i ∈ Q.complexK, i.conj (z • J + (X - J)) = Y := by
  let G₀ : End ℂ ((U × U) × W) :=
    ((LinearEquiv.prodComm ℂ U U).toLinearMap.comp (D.prodMap D)).prodMap R
  have hG₀ : ∀ (a b : U) (w : W), G₀ ((a, b), w) = ((D b, D a), R w) := by
    intro a b w
    rfl
  have hs₀ : ∀ v, Q.S (F v) = F (G₀ v) := by
    intro v
    rcases v with ⟨⟨a, b⟩, w⟩
    rw [hG₀ a b w]
    exact hs a b w
  have ht₀ : ∀ v, Q.S (L v) = L (G₀ v) := by
    intro v
    rcases v with ⟨⟨a, b⟩, w⟩
    rw [hG₀ a b w]
    exact ht a b w
  exact pencil_orbit_realization (F := F) (N := N) (z := z) (L := L) (G := G₀)
    hx hy hJ h hj hz hs₀ ht₀

end BMSZ.Theory.LeviExtension.Effective
