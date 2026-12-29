import CombUnipotent.Annihilator.WeightMultiplicity
import CombUnipotent.Annihilator.WeightProjection
import CombUnipotent.Annihilator.SimpleSigns

/-! # Lifting a weight vector through an intertwiner -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV.WeightSequence
open Wall Module
open scoped Classical

theorem on_weight {D : LieData} {B : Flag D} {M N : Fibre D.U} (q : M.V →ₗ[ℂ] N.V)
    (hq : ∀ u x, q (M.d u x) = N.d u (q x)) (μ : B.Weight) :
  ∀ x ∈ B.spaceAt M μ, q x ∈ B.spaceAt N μ :=
  by
    intro x hx H
    rw [← hq, hx H, map_smul]

theorem reflect_weight {D : LieData} {B : Flag D} {M N : Fibre D.U} (q : M.V →ₗ[ℂ] N.V)
    (hq : ∀ u x, q (M.d u x) = N.d u (q x)) (μ : B.Weight)
    (hi : Function.Injective q) :
  ∀ x, q x ∈ B.spaceAt N μ → x ∈ B.spaceAt M μ :=
  by
    intro x hx H
    apply hi
    rw [hq, map_smul, hx H]

theorem lift_weight {D : LieData} {B : Flag D} {M N : Fibre D.U} (q : M.V →ₗ[ℂ] N.V)
    (hq : ∀ u x, q (M.d u x) = N.d u (q x)) (μ : B.Weight)
    (hm : B.WeightBasis M) :
  ∀ x, q x ∈ B.spaceAt N μ → ∃ y ∈ B.spaceAt M μ, q y = q x :=
  by
    intro x hx
    obtain ⟨ι, b, ω, hb⟩ := hm
    obtain ⟨u, hu, hy⟩ := hb.project μ x
    refine ⟨M.d u x, hy, ?_⟩
    rw [hq u x]
    exact hu N (q x) hx

theorem shift_rho {D : LieData} {B : Flag D} (R : B.Roots) (a : R.simples) (μ : B.Weight) :
  R.reflect a.val (μ - R.rho) = R.reflect a.val μ + a.val.val - R.rho :=
  by
    rw [map_sub, R.reflect_apply a.val R.rho, R.simple_rho, one_smul]
    abel

end BMSZ.Counting.Continuation.AV.WeightSequence
