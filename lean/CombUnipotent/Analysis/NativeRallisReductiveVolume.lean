import CombUnipotent.Analysis.NativeRallisReductiveRadius
import CombUnipotent.Analysis.NativeRallisReductiveGrowth

/-! # Exponential volume growth and a Haar integrable inverse power -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Reductive
open MeasureTheory Filter Topology
open scoped Classical ENNReal

namespace Length

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
  (d : Length G) (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [μ.IsMulRightInvariant]

theorem volume :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ n : ℕ, μ.real {g | d.l g ≤ (n : ℝ) + 1} ≤
      c ^ n * μ.real {g | d.l g ≤ 1} := by
  obtain ⟨s,hs⟩ := length_cover d.l d.cont d.one (d.proper 2)
  let u : ℕ → ℝ := fun n ↦ μ.real {g | d.l g ≤ (n : ℝ) + 1}
  have hb (n : ℕ) : u (n+1) ≤ (s.card : ℝ) * u n := by
    have h := length_step d.l d.triangle d.cut s hs n (Nat.cast_nonneg n)
    unfold u
    rw [Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two]
    apply volume_cover μ s _ _ h
    apply measure_biUnion_ne_top s.finite_toSet
    intro a _
    rw [measure_preimage_mul_right]
    exact (d.proper _).measure_lt_top.ne
  refine ⟨s.card,Nat.cast_nonneg _,fun n ↦ ?_⟩
  simpa only [u,Nat.cast_zero,zero_add] using volume_iteration u _ (Nat.cast_nonneg _) hb n

variable [T2Space G]

theorem integrable_power : ∃ m : ℕ, Integrable (fun g ↦ (d.cost g ^ m)⁻¹) μ := by
  obtain ⟨c,hc,hv⟩ := d.volume μ
  let v := μ.real {g | d.l g ≤ 1}
  obtain ⟨m,hm⟩ := volume_summable c v hc
  let S (n : ℕ) : Set G := {g | (n:ℝ) ≤ d.l g ∧ d.l g ≤ n + 1}
  let f (g : G) := (d.cost g ^ m)⁻¹
  have hf : Continuous f := (d.continuous_cost.pow m).inv₀ fun g ↦ (pow_pos (d.pos _) _).ne'
  have hsub (n) : S n ⊆ {g | d.l g ≤ (n:ℝ) + 1} := fun _ h ↦ h.2
  have hs (n : ℕ) : IsCompact (S n) :=
    (d.proper (n + 1)).of_isClosed_subset
      ((isClosed_le continuous_const d.cont).inter (isClosed_le d.cont continuous_const)) (hsub n)
  have hi (n : ℕ) : IntegrableOn f (S n) μ := hf.continuousOn.integrableOn_compact (hs n)
  refine ⟨m,?_⟩
  change Integrable f μ
  rw [← integrableOn_univ,← length_shells d.l d.nonneg]
  refine integrableOn_iUnion_of_summable_integral_norm (s := S) hi ?_
  apply hm.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
  intro n
  refine (shell_integral μ _ (hs n).measurableSet (hs n).measure_lt_top.ne f
    (hi n) (((Real.exp 1 ^ m)⁻¹)^n) (fun g hg ↦ shell_decay hg.1 m)).trans ?_
  exact mul_le_mul_of_nonneg_right
    ((measureReal_mono (hsub n) (d.proper _).measure_lt_top.ne).trans (hv n)) (by positivity)

def weight : StarExact.Decay.Weight μ d.cost :=
  ⟨d.continuous_cost,d.lower,(d.integrable_power μ).choose,(d.integrable_power μ).choose_spec⟩

end Length

end BMSZ.Analysis.OpenCell.Reductive
