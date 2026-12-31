import CombUnipotent.LeviExtension.PencilOrbitSkew
import CombUnipotent.LeviExtension.PencilOrbitZero
import CombUnipotent.LeviExtension.PencilOrbitBasis
import CombUnipotent.LeviExtension.PencilOrbitMatrix
import CombUnipotent.LeviExtension.PencilOrbitCoefficient
import CombUnipotent.LeviExtension.PencilOrbitOrbit

/-! # A fixed middle realization on the full punctured parameter line -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Jordan ClassicalSpace
open BMSZ.Orbit.Isotropic BMSZ.Theory.LeviExtension.CompactBase
open BMSZ.ClassicalSpace.PolarOrbit
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ U] [FiniteDimensional ℂ W]

    {G : Type} [Group G] (s : Cover G Q)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- A fixed middle realization on the full punctured parameter line -/
theorem pencil_orbit_formula (T : ℂ → End ℂ V) (D : End ℂ U) (R N : End ℂ W)
    (hk : finrank ℂ U = finrank ℂ ↥E) (hn : IsNilpotent N)
    (hp : ∀ z, z ≠ 0 → T z ∈ Q.p)
    (hf : ∀ z : ℂ, z ≠ 0 →
      ∃ F : ((U × U) × W) ≃ₗ[ℂ] V,
        (∀ a b w, T z (F ((a,b),w)) = F ((z • a,(-z) • b),N w)) ∧
        ∀ a b w, Q.S (F ((a,b),w)) = F ((D b,D a),R w)) :
    ∃ y : End ℂ (middle Q E), y ∈ hE.adapted.space.p ∧ IsNilpotent y ∧
      (∃ r : W ≃ₗ[ℂ] ↥(middle Q E), (∀ w, hE.adapted.space.S (r w) = r (R w)) ∧
        ∀ w, y (r w) = r (N w)) ∧
      ∀ z : ℂ, z ≠ 0 → ∃ g : G, T z = total hE s g z y := by
  choose H hg ht using pencil_orbit_basis hE
  obtain ⟨F, h1, hs⟩ := hf 1 one_ne_zero
  have h : ∀ a b w, T 1 (F ((a, b), w)) = F ((a, -b), N w) := by
    intro a b w
    simpa only [neg_smul, one_smul] using h1 a b w
  have hx : T 1 ∈ Q.p := hp 1 one_ne_zero
  have hnil : IsNilpotent N := hn
  obtain ⟨n, hn'⟩ := hnil
  let J := T 1 ^ (2 * n + 1)
  have hJ : J ∈ Q.p := pencil_orbit_skew hx n
  have hj : ∀ a b w, J (F ((a, b), w)) = F ((a, -b), 0) := by
    intro a b w
    exact pencil_orbit_zero F N h n hn' a b w
  obtain ⟨l, hl, he⟩ := pencil_orbit_matrix hE F D R H hJ hj hk hs hg ht
  obtain ⟨y, hy, hny, hm, hr⟩ :=
    pencil_orbit_coefficient hE F D R l N hx hJ hl he hj hs h hn
  refine ⟨y, hy, hny, hr, ?_⟩
  intro z hz
  obtain ⟨L, hLz, hLs⟩ := hf z hz
  exact pencil_orbit_orbit hE F D R l N s L z hx (hp z hz) hJ h hj hLz hs hLs hl he y hm

end BMSZ.Theory.LeviExtension.Effective
