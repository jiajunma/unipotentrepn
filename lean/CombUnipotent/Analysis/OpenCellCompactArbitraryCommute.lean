import CombUnipotent.Analysis.OpenCellCompactArbitraryColumns

/-! # Commutation of the partially defined transporter with all auxiliary operators -/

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
variable {a : I → E →ₗ[ℝ] E} {b : I → D →ₗ[ℝ] D}
  (M : Hyperbolic.Space b) (hR : ∀ x y, ⟪M.R x,M.R y⟫_ℝ = ⟪x,y⟫_ℝ)
  (l w : E →ₗᵢ[ℝ] D) (hl : ∀ x y, M.form (l x) (l y) = 0)
  (hw : ∀ x y, M.form (w x) (w y) = 0)


include hR hl in
theorem transportPartial_commute {B : D → D} (r : E × E → E × E)
    (p : E × E → E × E)
    (hadj : ∀ x y, ⟪columns M l x,B y⟫_ℝ = ⟪columns M l (p x),y⟫_ℝ)
    (ha : ∀ x, B (columns M l x) = columns M l (r x))
    (hb : ∀ x, B (columns M w x) = columns M w (r x)) (x : D) :
    transportPartial M l w (B x) = B (transportPartial M l w x) := by
  have hm : coords M l (B x) = coords M l (B (columns M l (coords M l x))) := by
    apply coords_ext
    intro y
    rw [real_inner_comm (columns M l y),real_inner_comm (columns M l y),hadj,hadj,
      real_inner_comm x,coords_inner,real_inner_comm (columns M l (coords M l x)),
      coords_inner,coords_columns M hR l hl]
  rw [transportPartial_apply,transportPartial_apply,hm,ha,hb,coords_columns M hR l hl]

include hR hl in
theorem transportPartial_op (ha : ∀ i x, l (a i x) = b i (l x))
    (hb : ∀ i x, w (a i x) = b i (w x)) (i : I) (x : D) :
    transportPartial M l w (b i x) = b i (transportPartial M l w x) := by
  obtain ⟨j,hj⟩ := rotate M i
  obtain ⟨m,hm⟩ := M.transpose i
  obtain ⟨n,hn⟩ := rotate M m
  refine transportPartial_commute M hR l w hl (B := b i)
    (fun y ↦ (a i y.1,a j y.2)) (fun y ↦ (a m y.1,a n y.2))
    ?_ (columns_commute M ha hj) (columns_commute M hb hj) x
  intro y z
  rw [hm,columns_commute M ha hn]

include hR hl in
theorem transportPartial_rotate (x : D) :
    transportPartial M l w (M.R x) = M.R (transportPartial M l w x) := by
  refine transportPartial_commute M hR l w hl (B := M.R)
    (fun y ↦ (M.sign • y.2,y.1)) (fun y ↦ M.sign • (M.sign • y.2,y.1))
    ?_ (fun y ↦ columns_rotate M y hR) (fun y ↦ columns_rotate M y hR) x
  intro y z
  rw [map_smul,real_inner_smul_left,← columns_rotate M y hR,real_inner_comm (M.R z),
    M.flip,real_inner_comm z]

end CompactFlags

end Compact
end BMSZ.Analysis.OpenCell
