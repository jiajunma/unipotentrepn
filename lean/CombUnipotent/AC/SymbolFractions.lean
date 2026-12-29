import Mathlib.Algebra.Module.LocalizedModule.Exact

/-! # Clearing denominators over the commutative symbol ring -/

namespace BMSZ.AC.Filtered
open LocalizedModule

theorem cycle_denominator {B : Type} [CommRing B] (S : Submonoid B)
    {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module B X] [Module B Y] [Module B Z]
    (d : X →ₗ[B] Y) (e : Y →ₗ[B] Z)
    (h : Function.Exact
      (IsLocalizedModule.map S (mkLinearMap S X) (mkLinearMap S Y) d)
      (IsLocalizedModule.map S (mkLinearMap S Y) (mkLinearMap S Z) e))
    (y : Y) (hy : e y = 0) :
  ∃ s : S, ∃ x : X, d x = (s : B) • y :=
  by
    have hz : IsLocalizedModule.map S (mkLinearMap S Y) (mkLinearMap S Z) e
        (LocalizedModule.mk y (1 : S)) = 0 := by
      rw [IsLocalizedModule.map_LocalizedModules, hy, LocalizedModule.zero_mk]
    obtain ⟨w, hw⟩ := (h (LocalizedModule.mk y (1 : S))).mp hz
    induction w using LocalizedModule.induction_on with
    | _ x t =>
      rw [IsLocalizedModule.map_LocalizedModules, LocalizedModule.mk_eq] at hw
      obtain ⟨u, hu⟩ := hw
      refine ⟨u * t, (u : B) • x, ?_⟩
      rw [map_smul, Submonoid.coe_mul, mul_smul]
      simpa only [one_smul, Submonoid.smul_def, Submonoid.coe_one] using hu

theorem localized_bijective {B : Type} [CommRing B] (S : Submonoid B)
    {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Module B X] [Module B Y]
    (f : X →ₗ[B] Y) (ho : Function.Surjective f)
    (ht : ∀ x : X, f x = 0 → ∃ s : S, (s : B) • x = 0) :
  Function.Bijective (IsLocalizedModule.map S (mkLinearMap S X) (mkLinearMap S Y) f) :=
  by
    refine ⟨?_, IsLocalizedModule.map_surjective S (mkLinearMap S X) (mkLinearMap S Y) f ho⟩
    rw [injective_iff_map_eq_zero]
    intro ref H
    induction ref using LocalizedModule.induction_on with
    | _ x t =>
      rw [IsLocalizedModule.map_LocalizedModules, ← LocalizedModule.zero_mk (1 : S),
        LocalizedModule.mk_eq] at H
      obtain ⟨u, hu⟩ := H
      simp only [Submonoid.smul_def, Submonoid.coe_one, one_smul, smul_zero] at hu
      obtain ⟨v, hv⟩ := ht ((u : B) • x) (by rw [map_smul, hu])
      rw [← LocalizedModule.zero_mk (1 : S), LocalizedModule.mk_eq]
      refine ⟨v * u, ?_⟩
      simpa only [Submonoid.smul_def, Submonoid.coe_one, Submonoid.coe_mul,
        one_smul, smul_zero, mul_smul] using hv

end BMSZ.AC.Filtered
