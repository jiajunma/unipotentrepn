import CombUnipotent.Howe.PowerApproximation
import CombUnipotent.Howe.SmallProfile
import CombUnipotent.Howe.ScaleParts

/-!
# First derivative bounds and functoriality for local smoothing

All bounds for a fixed test and controlled seminorm hold simultaneously
on the full representation space. The smoothing uses the supplied cover.
-/

noncomputable section
namespace BMSZ.Howe.Scale
open Analysis.OpenCell.Frechet MeasureTheory Filter Topology
open scoped SchwartzMap LineDeriv

variable {G B E F : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedRing B] [NormedAlgebra ℝ B] [FiniteDimensional ℝ B]
  {n : ℕ} {c : Coordinates G B n}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [CompleteSpace E]
  {π : G →* (E →L[ℂ] E)} {D : Fin n → E →L[ℂ] E}
  (hs : ∀ x, Continuous fun g ↦ π g x) (hd : ∀ j, Generates π (c.d j) (D j))

namespace Window

variable (a : Window c)

theorem bounded (q : Controlled π) (φ : 𝓢(Box n, ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ r v, q.p (a.smear hs r φ v) ≤ C * q.p v := by
  obtain ⟨C, _, hC⟩ := a.cost_bound q
  refine ⟨max (C * (∫ x, ‖φ x‖)) 1, one_pos.trans_le (le_max_right _ _), fun r v ↦ ?_⟩
  exact (a.smear_bound hs q hC r φ v).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (apply_nonneg _ _))

include hd in
theorem first_bound [T2Space E] (q : Controlled π) (φ : 𝓢(Box n, ℂ)) (j : Fin n) :
    ∃ C : ℝ, ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ v,
      r * q.p (D j (a.smear hs r φ v)) ≤ C * q.p v := by
  let b := a.mul (axis j)
  let u (k : Fin n) := ∂_{axis k} φ
  let d (k : Fin n) := (b k).diff (axis k)
  choose C hC h₁ using fun k ↦ (b k).bounded hs q (u k)
  choose R hR h₂ using fun k ↦ (d k).bounded hs q φ
  refine ⟨∑ k, (C k + R k), fun r hr hr' v ↦ ?_⟩
  have he := a.scaled_generator hs hd hr.ne' φ v (axis j)
  rw [derived_axis] at he
  have he' := congrArg q.p he
  rw [map_smul_eq_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, map_neg_eq_map] at he'
  rw [he', Finset.sum_mul]
  obtain ⟨L, hL, hl⟩ := norming q.cont
    (∑ k, ((b k).smear hs r (u k) v + (r:ℂ) • (d k).smear hs r φ v))
  rw [← hl, map_sum]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum (fun k _ ↦ (hL _).trans ((map_add_le_add _ _ _).trans ?_))
  rw [add_mul, map_smul_eq_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  exact add_le_add (h₁ k r v) ((mul_le_of_le_one_left (apply_nonneg _ _) hr').trans (h₂ k r v))

include hd in
theorem uniform_bound [T2Space E] (q : Controlled π) (φ : 𝓢(Box n, ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x,
      q.p (a.smear hs h φ x) ≤ C * q.p x ∧
      ∀ j, h * q.p (D j (a.smear hs h φ x)) ≤ C * q.p x := by
  obtain ⟨C, hc, hC⟩ := a.bounded hs q φ
  choose R hR using a.first_bound hs hd q φ
  obtain ⟨B, hb⟩ := (Set.finite_range R).bddAbove
  refine ⟨max C B, hc.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with h hh x
  exact ⟨(hC h x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (apply_nonneg _ _)),
    fun j ↦ (hR j h hh.1 hh.2.le x).trans (mul_le_mul_of_nonneg_right
      ((hb (Set.mem_range_self j)).trans (le_max_right _ _)) (apply_nonneg _ _))⟩

variable [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  [PolynormableSpace ℂ F] [FirstCountableTopology F] [CompleteSpace F] [T2Space F]
  {σ : G →* (F →L[ℂ] F)}

theorem natural (ht : ∀ x, Continuous fun g ↦ σ g x)
    (T : E →L[ℂ] F) (he : ∀ g x, T (π g x) = σ g (T x))
    (h : ℝ) (φ : 𝓢(Box n, ℂ)) (x : E) :
    T (a.smear hs h φ x) = a.smear ht h φ (T x) := by
  have : SeparatingDual ℂ F := by
    constructor
    intro z hz
    obtain ⟨p, hp⟩ := (PolynormableSpace.withSeminorms ℂ F).separating_of_T1 z hz
    obtain ⟨L, _, e⟩ := norming p.prop z
    exact ⟨L, fun hL ↦ hp (by rw [← e, hL, norm_zero])⟩
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  change (L.comp T) (a.smear hs h φ x) = _
  rw [(a.applied hs h φ x (L.comp T)).2, (a.applied ht h φ (T x) L).2]
  simp only [ContinuousLinearMap.comp_apply, he]

end Window

section Majorant

variable {H V : Type} [Group H] [TopologicalSpace H]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  {ρ : H →* (V →L[ℂ] V)}

/-- Cofinality of continuous seminorms satisfying a translate estimate. -/
def Cofinal (ρ : H →* (V →L[ℂ] V)) : Prop :=
  ∀ p : Seminorm ℂ V, Continuous p → ∃ q : Controlled ρ, p ≤ q.p

theorem Cofinal.majorize (h : Cofinal ρ) (p : Seminorm ℂ V) (hp : Continuous p)
    {ι : Type} [Fintype ι] (M : ι → V →L[ℂ] V) :
    ∃ q : Controlled ρ, ∀ v j, p (M j v) ≤ q.p v := by
  classical
  suffices ∀ s : Finset ι, ∃ q : Controlled ρ, ∀ v, ∀ j ∈ s, p (M j v) ≤ q.p v by
    obtain ⟨q, hq⟩ := this Finset.univ
    exact ⟨q, fun v j ↦ hq v j (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨q, _⟩ := h p hp
    exact ⟨q, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨q, hq⟩ := ih
    obtain ⟨r, hr⟩ := h (p.comp (M i).toLinearMap + q.p) ((hp.comp (M i).continuous).add q.cont)
    refine ⟨r, fun v j hj ↦ le_trans ?_ (hr v)⟩
    change p (M j v) ≤ p (M i v) + q.p v
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact le_add_of_nonneg_right (apply_nonneg _ _)
    exact (hq v j hj).trans (le_add_of_nonneg_left (apply_nonneg _ _))

end Majorant

variable [T2Space E]

/-- A concrete smoothing using the same profile for every representation. -/
def smoothing (c : Coordinates G B n) (hs : ∀ x, Continuous fun g ↦ π g x)
    (hd : ∀ j, Generates π (c.d j) (D j)) (hc : Cofinal π) : Smoothing π D where
  A h := (Window.unit c).smear hs h (profile n 1 one_pos).f
  close q := by
    obtain ⟨p, hp⟩ := hc.majorize q.p q.cont D
    obtain ⟨C, hC, he⟩ := first_error c hs hd q
    refine ⟨p, C, hC, ?_⟩
    filter_upwards [he 1 one_pos] with h hh x
    simpa only [mul_one] using hh (profile n 1 one_pos) x (p.p x) (apply_nonneg _ _) (hp x)
  bounded q := (Window.unit c).uniform_bound hs hd q (profile n 1 one_pos).f

end BMSZ.Howe.Scale
