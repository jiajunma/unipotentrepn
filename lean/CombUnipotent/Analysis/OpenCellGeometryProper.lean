import CombUnipotent.Analysis.OpenCellGeometryRapid

/-! # A proper smooth matrix coordinate for a compact transversal -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Induction
open MeasureTheory Topology Real ContDiff

variable {G K : Type*} [TopologicalSpace G] [TopologicalSpace K] [CompactSpace K]
  [MeasurableSpace G] {dg : Measure G} {n : ℕ} {J : Coord n → ℝ}
  {T : Cartan dg J}

theorem Expands.proper {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : G → V →L[ℝ] V} (h : Expands T A) (kak : K × Coord n → G)
    (hk : Continuous kak) (hc : ∀ g, ∃ k, kak (k,T.coord g) = g)
    {t : G → ℝ} (ht : Continuous t) (hb : ∀ g, ‖A g‖ ≤ t g) : IsProperMap t := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨ht,fun s hs ↦ ?_⟩
  obtain ⟨C,hC⟩ := hs.bddAbove
  let D := Set.univ (α := K) ×ˢ Metric.closedBall (0 : Coord n) |C|
  have hD : IsCompact D := isCompact_univ.prod (isCompact_closedBall _ _)
  refine (hD.image hk).of_isClosed_subset (hs.isClosed.preimage ht) ?_
  intro g hg
  obtain ⟨k,hgk⟩ := hc g
  refine ⟨(k,T.coord g),⟨Set.mem_univ k,?_⟩,hgk⟩
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (abs_nonneg _)]
  intro i
  obtain ⟨x,hx,he⟩ := h g i
  have e := (A g).le_opNorm x
  rw [hx,mul_one,he] at e
  rw [Real.norm_eq_abs]
  exact (le_add_of_nonneg_right zero_le_one).trans ((add_one_le_exp _).trans
    (e.trans ((hb _).trans ((hC hg).trans (le_abs_self C)))))

section
variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype ι]

/-- Dimension plus the squared Hilbert--Schmidt norm. -/
def radius (b : OrthonormalBasis ι ℝ V) (A : V →L[ℝ] V) : ℝ :=
  ∑ i, (1 + ‖A (b i)‖^2)

theorem continuous_radius (b : OrthonormalBasis ι ℝ V) :
    Continuous (radius b) := by unfold radius; fun_prop

theorem smooth_radius (b : OrthonormalBasis ι ℝ V) : ContDiff ℝ ∞ (radius b) := by
  unfold radius
  exact ContDiff.sum fun _ _ ↦ contDiff_const.add (ContDiff.norm_sq ℝ
    (contDiff_id.clm_apply contDiff_const))

theorem norm_le_radius (b : OrthonormalBasis ι ℝ V) (A : V →L[ℝ] V) : ‖A‖ ≤ radius b A := by
  apply A.opNorm_le_bound (by unfold radius; positivity)
  intro x
  conv_lhs => rw [← b.sum_repr x,map_sum]
  refine (norm_sum_le _ _).trans ?_
  rw [radius,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [map_smul,norm_smul,b.repr_apply_apply,mul_comm]
  have he := norm_inner_le_norm (𝕜 := ℝ) (b i) x
  rw [b.orthonormal.norm_eq_one,one_mul] at he
  exact mul_le_mul (by nlinarith [sq_nonneg (‖A (b i)‖ - 1)]) he (norm_nonneg _)
    (by positivity)

theorem radius_left (b : OrthonormalBasis ι ℝ V) {A B : V →L[ℝ] V}
    (k : V ≃ₗᵢ[ℝ] V) (h : ∀ x, A x = k (B x)) : radius b A = radius b B := by
  simp only [radius,h,k.norm_map]

theorem Expands.proper_radius {A : G → V →L[ℝ] V} (h : Expands T A)
    (kak : K × Coord n → G) (hk : Continuous kak) (hc : ∀ g, ∃ k, kak (k,T.coord g) = g)
    (b : OrthonormalBasis ι ℝ V) (ha : Continuous A) :
    IsProperMap (radius b ∘ A) :=
  h.proper kak hk hc ((continuous_radius b).comp ha) (fun g ↦ norm_le_radius b (A g))

end
end BMSZ.Analysis.OpenCell.Induction
