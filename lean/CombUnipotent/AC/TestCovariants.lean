import CombUnipotent.AC.NilpotentTest
import CombUnipotent.AC.SliceEquivariant
import CombUnipotent.Analysis.IntegralFockCovariants

/-! # Finite arbitrary tests on the entire nilpotent thickening -/

noncomputable section

namespace BMSZ.AC
open Module Orbit Analysis.SectionTen Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit HarishChandra
open scoped Classical

variable {V G X Y : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [FiniteDimensional ℂ V] {Q : ClassicalSpace V} {s : Cover G Q}

namespace CompactTest

open Covariants

variable [Module (Poly V) X] [IsScalarTower ℂ (Poly V) X] {u : G → X →+ X}

omit [FiniteDimensional ℂ V] in
/-- Testing on an inverse translate shows that only the polynomial
coefficients need to move in a relation between compact maps. -/
theorem translatable (d : Compatible s u) (τ : G →* Module.End ℂ Y) :
    Translatable s id (compactMaps τ (Affine.rep d)) := by
  intro B hB p f hf he k
  apply LinearMap.ext
  intro y
  let a := τ k⁻¹ y
  have ha : τ k a = y := by
    change (τ k * τ k⁻¹) y = y
    rw [← map_mul,mul_inv_cancel,map_one]
    rfl
  have hv : u k (f a) = f y := (hf k a).symm.trans (congrArg f ha)
  rw [← hv,← he]
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,map_sum,d.semi]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hb : u k (i.val a) = i.val y := (hB i k a).symm.trans (congrArg i.val ha)
  rw [hb]
  rfl

omit [FiniteDimensional ℂ V] [Group G] in
theorem hom_power {I : Ideal (Poly V)} {m : ℕ} (h : power X I m = ⊥) :
    power (Y →ₗ[ℂ] X) I m = ⊥ := by
  apply Cycle.power_iff.mpr
  intro p hp
  apply Module.mem_annihilator.mpr
  intro f
  apply LinearMap.ext
  intro y
  exact Module.mem_annihilator.mp (Cycle.power_iff.mp h hp) (f y)

variable [FiniteDimensional ℂ Y] [IsNoetherian (Poly V) X]

omit [FiniteDimensional ℂ V] [Group G] in
theorem hom_noetherian : IsNoetherian (Poly V) (Y →ₗ[ℂ] X) := by
  let b := finBasis ℂ Y
  let f : (Y →ₗ[ℂ] X) →ₗ[Poly V] (Fin (finrank ℂ Y) → X) :=
    { toFun := fun u i ↦ u (b i), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact isNoetherian_of_injective f (fun _ _ h ↦ b.ext fun i ↦ congrFun h i)

/-- The Reynolds argument applies to the full group. No choice of
central character or extension of the test to another group is needed. -/
theorem finite (d : Compatible s u) (τ : G →* Module.End ℂ Y) {m : ℕ}
    (h : power X (nilIdeal Q) m = ⊥) :
    FiniteDimensional ℂ (compactMaps τ (Affine.rep d)) := by
  rw [nilIdeal_eq] at h
  have := hom_noetherian (V := V) (X := X) (Y := Y)
  apply Covariants.finite (h := translatable d τ) (hm := hom_power h)
  intro k hk
  rw [Q.compactGroup_eq] at hk
  exact s.onto k hk.2

end CompactTest

end BMSZ.AC
