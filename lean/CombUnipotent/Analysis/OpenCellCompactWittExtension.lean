import CombUnipotent.Analysis.OpenCellCompactWittIntertwine

/-! # Witt extension for the coisotropic embeddings of the open orbit -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped InnerProductSpace
namespace Hyperbolic
variable {U Z D I : Type*}
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [AddCommGroup U] [Module ℝ U]
  {a : I → U →ₗ[ℝ] U} {b : I → D →ₗ[ℝ] D} {c : I → Z →ₗ[ℝ] Z}
  {e f : U × Z →ₗ[ℝ] D}
namespace Space
variable (M : Space b) (he : Function.Injective e)

variable [FiniteDimensional ℝ U]
  (hd : Module.finrank ℝ D = Module.finrank ℝ U + 2 * Module.finrank ℝ Z)
  (hr : ∀ z x, M.form (e (0,z)) (e x) = 0)

def basis : ((U × Z) × Z) ≃ₗ[ℝ] D :=
  LinearEquiv.ofBijective (M.complete he)
    ⟨M.injective he hr,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by rw [Module.finrank_prod,Module.finrank_prod,hd]; omega)).mp (M.injective he hr)⟩

include hd he hr in
theorem extend (hf : Function.Injective f)
    (hi : ∀ i (x : U × Z), e (a i x.1,c i x.2) = b i (e x))
    (hj : ∀ i (x : U × Z), f (a i x.1,c i x.2) = b i (f x))
    (h : ∀ x y, M.form (e x) (e y) = M.form (f x) (f y)) :
    ∃ L : D ≃ₗ[ℝ] D, (∀ x, L (e x) = f x) ∧
      (∀ i x, L (b i x) = b i (L x)) ∧ ∀ x y, M.form (L x) (L y) = M.form x y := by
  have hr' : ∀ z x, M.form (f (0,z)) (f x) = 0 := fun z x ↦
    (h (0,z) x).symm.trans (hr z x)
  let E := M.basis he hd hr
  let F := M.basis hf hd hr'
  let L := E.symm.trans F
  have eq (x) : L (M.complete he x) = M.complete hf x := by
    change F (E.symm (E x)) = F x
    rw [LinearEquiv.symm_apply_apply]
  refine ⟨L,?_,?_,?_⟩
  · intro x
    simpa only [M.complete_eq,map_zero,add_zero] using eq (x,0)
  · intro i x
    obtain ⟨u,rfl⟩ := E.surjective x
    change L (b i (M.complete he u)) = b i (L (M.complete he u))
    rw [← M.complete_commute he hi,eq,eq,M.complete_commute hf hj]
  · intro x y
    obtain ⟨u,rfl⟩ := E.surjective x
    obtain ⟨v,rfl⟩ := E.surjective y
    change M.form (L (M.complete he u)) (L (M.complete he v)) =
      M.form (M.complete he u) (M.complete he v)
    rw [eq,eq,M.formula he hr,M.formula hf hr',h]

end Space
end Hyperbolic
end Compact
end BMSZ.Analysis.OpenCell
