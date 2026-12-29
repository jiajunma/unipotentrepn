import CombUnipotent.Analytic.ExpLines
import CombUnipotent.Analytic.LieImages
import CombUnipotent.Analytic.Ratios
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Changes of Lie model for triples and their centralizers -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real

theorem map_triple_equiv {L : Type*} [ComplexLie L] {M : Type*} [ComplexLie M] (A : L ≃ₗ⁅ℂ⁆ M)
    (h e f : L) :
    Triple (A h) (A e) (A f) ↔ Triple h e f := by
  constructor
  · intro t
    have ht := map_triple A.symm.toLieHom t
    change Triple (A.symm (A h)) (A.symm (A e)) (A.symm (A f)) at ht
    simpa only [A.symm_apply_apply] using ht
  · intro t
    exact map_triple A.toLieHom t

theorem even_lie_equiv {L : Type*} [ComplexLie L] {M : Type*} [ComplexLie M] (A : L ≃ₗ⁅ℂ⁆ M) (h : L) :
    EvenWeights (A h) ↔ EvenWeights h := by
  constructor
  · exact fun he => pull_even A.toLieHom A.injective he
  · exact fun he => push_even_bijective A.toLieHom A.surjective he A.injective

theorem fix_map_equivalence {L : Type*} [ComplexLie L] {M : Type*} [ComplexLie M] (A : L →ₗ⁅ℂ⁆ M)
    (hi : Function.Injective A) (x : L) :
    Submodule.map A.toLinearMap (lieFix x) = LinearMap.range A.toLinearMap ⊓ lieFix (A x) := by
  rw [← fix_preimage A hi x, Submodule.map_comap_eq] <;> exact inf_comm _ _

theorem positive_push {L : Type*} [ComplexLie L] {M : Type*} [ComplexLie M] (A : L →ₗ⁅ℂ⁆ M) (h : L) :
    Submodule.map A.toLinearMap (Submodule.span ℂ (positive h)) ≤ Submodule.span ℂ (positive (A h)) := by
  rw [Submodule.map_span]
  apply Submodule.span_mono
  rintro _ ⟨v, ⟨j, hj, hv⟩, rfl⟩
  refine ⟨j, hj, ?_⟩
  change ⁅A h, A v⁆ = (j : ℂ) • A v
  rw [← A.map_lie, hv, map_smul]

end BMSZ.Counting.Analytic
