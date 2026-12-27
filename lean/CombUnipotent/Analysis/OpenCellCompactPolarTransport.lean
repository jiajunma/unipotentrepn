import CombUnipotent.Analysis.OpenCellCompactPolarColumns

/-! # An orthogonal transporter of maximal isotropic planes -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped InnerProductSpace
namespace CompactFlags
variable {E D I : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
variable {l : E →ₗᵢ[ℝ] D} {a : I → E →ₗ[ℝ] E} {b : I → D →ₗ[ℝ] D}
  {u : E →ₗ[ℝ] D}
variable (M : Hyperbolic.Space b)
    (hR : ∀ x y, ⟪M.R x,M.R y⟫_ℝ = ⟪x,y⟫_ℝ)
    (hd : Module.finrank ℝ D = 2 * Module.finrank ℝ E)
    (hl : ∀ x y, M.form (l x) (l y) = 0)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ D] in
theorem columns_commute (ha : ∀ i x, l (a i x) = b i (l x))
    {i j : I} (hj : ∀ z, b i (M.R z) = M.R (b j z)) (x : E × E) :
    b i (columns M l x) = columns M l (a i x.1,a j x.2) := by
  rw [columns_apply,columns_apply,map_add,hj,ha,ha]

include hR hd hl in
theorem transport (ha : ∀ i x, l (a i x) = b i (l x)) {w : E →ₗᵢ[ℝ] D}
    (hw : ∀ x y, M.form (w x) (w y) = 0) (hb : ∀ i x, w (a i x) = b i (w x)) :
    ∃ k : D ≃ₗᵢ[ℝ] D, (∀ x, k (l x) = w x) ∧
      (∀ i x, k (b i x) = b i (k x)) ∧ ∀ x, k (M.R x) = M.R (k x) := by
  let S := LinearEquiv.ofBijective (columns M l) (columns_bijective M hR hd hl)
  let T := LinearEquiv.ofBijective (columns M w) (columns_bijective M hR hd hw)
  let A := S.symm.trans T
  have he (x) : A (columns M l x) = columns M w x := by
    change T (S.symm (S x)) = T x
    rw [LinearEquiv.symm_apply_apply]
  have hA (x y) : ⟪A x,A y⟫_ℝ = ⟪x,y⟫_ℝ := by
    obtain ⟨x,rfl⟩ := (columns_bijective M hR hd hl).2 x
    obtain ⟨y,rfl⟩ := (columns_bijective M hR hd hl).2 y
    rw [he,he,columns_inner M hR hl,columns_inner M hR hw]
  let k := LinearIsometryEquiv.ofSurjective (A.toLinearMap.isometryOfInner hA) A.surjective
  have hk (x) : k (columns M l x) = columns M w x := he x
  refine ⟨k,fun x ↦ ?_,fun i x ↦ ?_,fun x ↦ ?_⟩
  · simpa only [columns_apply,map_zero,add_zero] using hk (x,0)
  · obtain ⟨j,hj⟩ := rotate M i
    obtain ⟨x,rfl⟩ := (columns_bijective M hR hd hl).2 x
    rw [columns_commute M ha hj,hk,hk,columns_commute M hb hj]
  · obtain ⟨x,rfl⟩ := (columns_bijective M hR hd hl).2 x
    rw [columns_rotate M x hR,hk,hk,columns_rotate M x hR]

include hR hd hl in
theorem take_plane (ha : ∀ i x, l (a i x) = b i (l x))
    (hu : ∀ i x, u (a i x) = b i (u x)) (hi : Function.Injective u)
    (hz : ∀ x y, M.form (u x) (u y) = 0) :
    ∃ k : D ≃ₗᵢ[ℝ] D, (∀ x, ∃ y, k (l x) = u y) ∧
      (∀ i x, k (b i x) = b i (k x)) ∧ ∀ x, k (M.R x) = M.R (k x) := by
  obtain ⟨w,hw,h'⟩ := normalize ha M.transpose hu hi
  have ht (x y) : M.form (w x) (w y) = 0 := by
    obtain ⟨x',e⟩ := h' x
    obtain ⟨y',e'⟩ := h' y
    rw [e,e',hz]
  obtain ⟨k,hk,hc,hr⟩ := transport M hR hd hl ha ht hw
  exact ⟨k,fun x ↦ by rw [hk]; exact h' x,hc,hr⟩

end CompactFlags
end Compact
end BMSZ.Analysis.OpenCell
