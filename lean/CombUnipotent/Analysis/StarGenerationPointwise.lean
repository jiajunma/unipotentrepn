import CombUnipotent.Analysis.StarGenerationComparison

/-! # Pointwise scalar bounds on the algebraic dual suffice -/

noncomputable section
namespace BMSZ.Analysis.StarExact.Decay.Weight
open MeasureTheory Filter Topology QuotientDual
open scoped NNReal

variable {K : Type*} [Group K] {G : Type*} [Group G] [MeasurableSpace G]
  [TopologicalSpace G] {dg : Measure G} {w : G → ℝ} (W : Weight dg w)
  {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  {i : K →* G} {t : G →* X →L[ℂ] X} {v : X}

/-- The comparison may be supplied on each vector separately. No control
of the dependence of the constant on that vector is assumed. -/
def Pointwise (i : K →* G) (t : G →* X →L[ℂ] X) (v : X) : Prop :=
  ∀ (n : ℕ) (x : X), ∃ C : ℝ, ∀ L : X →L[ℂ] ℂ, CompactFunctional i t L →
    Integrable (fun g ↦ W.size n g * ‖L (t g v)‖) dg →
    ‖L x‖ ≤ C * ∫ g, W.size n g * ‖L (t g v)‖ ∂dg

variable [PolynormableSpace ℂ X] [BaireSpace X]

theorem uniformize (h : W.Pointwise i t v) : W.FiniteLower i t v := by
  intro n
  let D := {L : X →L[ℂ] ℂ // CompactFunctional i t L ∧
    Integrable (fun g ↦ W.size n g * ‖L (t g v)‖) dg}
  let q (L : D) := ∫ g, W.size n g * ‖L.val (t g v)‖ ∂dg
  let B (m : ℕ) := ⋂ L : D, {x : X | ‖L.val x‖ ≤ m * q L}
  have hc (m : ℕ) : IsClosed (B m) := isClosed_iInter fun L ↦
    isClosed_le L.val.continuous.norm continuous_const
  have hu : ⋃ m, B m = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ ?_
    obtain ⟨C,hC⟩ := h n x
    obtain ⟨m,hm⟩ := exists_nat_gt C
    refine Set.mem_iUnion.mpr ⟨m,Set.mem_iInter.mpr fun L ↦ ?_⟩
    exact (hC L.val L.prop.1 L.prop.2).trans (mul_le_mul_of_nonneg_right hm.le
      (integral_nonneg fun g ↦ mul_nonneg (W.size_pos n g).le (norm_nonneg _)))
  obtain ⟨m,x,hx⟩ := nonempty_interior_of_iUnion_of_closed hc hu
  have ht : Tendsto (fun z : X ↦ x + z) (𝓝 0) (𝓝 x) :=
    (continuous_const.add continuous_id).tendsto' _ _ (add_zero x)
  obtain ⟨p,hp,hp'⟩ := (PolynormableSpace.hasBasis_zero_ball ℂ X).mem_iff.mp
    (ht (mem_interior_iff_mem_nhds.mp hx))
  let c : ℝ≥0 := ⟨4*m,by positivity⟩
  refine ⟨c • p,continuous_const.mul hp,fun L hL hi ↦ ?_⟩
  let u : D := ⟨L,hL,hi⟩
  have hb (z) (hz : p z ≤ 1) : ‖L z‖ ≤ (4*(m : ℝ)) * q u := by
    have hz' : p ((2 : ℂ)⁻¹ • z) < 1 := by
      rw [map_smul_eq_mul,norm_inv]
      norm_num
      linarith
    have hs : x + (2 : ℂ)⁻¹ • z ∈ B m := hp' (p.mem_ball_zero.mpr hz')
    have h₁ : ‖L (x + (2 : ℂ)⁻¹ • z)‖ ≤ m * q u := Set.mem_iInter.mp hs u
    have h₂ : ‖L x‖ ≤ m * q u := Set.mem_iInter.mp (interior_subset hx) u
    have h₃ := (norm_sub_le _ _).trans (add_le_add h₁ h₂)
    rw [map_add,add_sub_cancel_left,map_smul,norm_smul,norm_inv] at h₃
    norm_num at h₃
    linarith
  intro z
  change ‖L z‖ ≤ (4 * (m:ℝ) * p z) * q u
  rw [mul_comm (4 * (m:ℝ)),mul_assoc]
  exact seminorm_le hb z

end BMSZ.Analysis.StarExact.Decay.Weight
