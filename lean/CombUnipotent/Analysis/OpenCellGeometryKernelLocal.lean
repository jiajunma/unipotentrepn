import CombUnipotent.Analysis.OpenCellGeometryKernelTensor

/-! # Lifting compact weakly smooth vectors through one scalar chart -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Kernel
open MeasureTheory Filter Topology Real
open scoped NNReal SchwartzMap

open Frechet ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
  [IsUniformAddGroup E] [PolynormableSpace ℂ E] [CompleteSpace E] [T2Space E]
  [FirstCountableTopology E]

variable {u : V → E}

omit [MeasurableSpace V] [BorelSpace V] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [CompleteSpace E] [T2Space E] [FirstCountableTopology E] in
theorem plateau (hs : HasCompactSupport u) :
    ∃ b : 𝓢(V,ℂ), ∀ x, b x • u x = u x := by
  obtain ⟨r,hr⟩ := Metric.isBounded_iff_subset_closedBall (0 : V) |>.mp
    (show IsCompact (tsupport u) from hs).isBounded
  let b : ContDiffBump (0 : V) := ⟨|r| + 1,|r| + 2,by positivity,by linarith⟩
  let c := fun x ↦ (b x : ℂ)
  have hc : ContDiff ℝ ∞ c := Complex.ofRealCLM.contDiff.comp b.contDiff
  have hs' : HasCompactSupport c := b.hasCompactSupport.comp_left Complex.ofReal_zero
  refine ⟨hs'.toSchwartzMap hc,fun x ↦ ?_⟩
  by_cases hx : u x = 0
  · simp [hx]
  have hm : x ∈ Metric.closedBall 0 b.rIn :=
    Metric.closedBall_subset_closedBall (show r ≤ |r|+1 from
      (le_abs_self _).trans (le_add_of_nonneg_right one_pos.le))
      (hr (subset_tsupport u hx))
  change (b x : ℂ) • u x = u x
  rw [b.one_of_mem_closedBall hm,Complex.ofReal_one,one_smul]

variable {F Y : Type*} [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]

theorem local_lift (hc : Continuous u) (hs : HasCompactSupport u)
    (hd : ∀ L : E →L[ℂ] ℂ, ContDiff ℝ ∞ (L ∘ u))
    (T : 𝓢(V,ℂ) →L[ℂ] F) (ev : Y → CompletedTensor E F →L[ℂ] E)
    (z : Y → V) (α : Y → ℂ)
    (he : ∀ y v f, ev y (pureTensor v (T f)) = (α y * f (z y)) • v) :
    ∃ w, ∀ y, ev y w = α y • u (z y) := by
  let h := Rapid.of_supported hc hs hd
  obtain ⟨b,hb⟩ := plateau hs
  let D := CompletedTensor.map (ContinuousLinearMap.id ℂ E) T
  refine ⟨D (h.tensor b),fun y ↦ ?_⟩
  have hD (v f) : (ev y).comp D (pureTensor v f) = (α y * f (z y)) • v := by
    rw [ContinuousLinearMap.comp_apply,show D (pureTensor v f) = pureTensor v (T f) from
      CompletedTensor.map_pure _ _ _ _,he]
  have ha (L : E →L[ℂ] ℂ) : L (ev y (D (h.tensor b))) = L (α y • u (z y)) := by
    let P := L.comp ((ev y).comp D)
    have hp (v f) : P (pureTensor v f) = f (z y) * (α y • L) v := by
      rw [show P (pureTensor v f) = L ((ev y).comp D (pureTensor v f)) from rfl,
        hD,map_smul,smul_eq_mul]
      change _ = _ * (α y * L v)
      ring
    exact (h.tensor_apply b (z y) (α y • L) P hp).trans (by
      change b (z y) * (α y * L (u (z y))) = _
      rw [mul_left_comm,← smul_eq_mul (b (z y)),← map_smul,hb,map_smul,smul_eq_mul])
  by_contra hn
  obtain ⟨p,hp⟩ := (PolynormableSpace.withSeminorms ℂ E).separating_of_T1
    _ (sub_ne_zero.mpr hn)
  obtain ⟨L,_,he⟩ := norming p.property (ev y (D (h.tensor b)) - α y • u (z y))
  apply hp
  rw [← he,map_sub,ha,sub_self,norm_zero]

end BMSZ.Analysis.OpenCell.Kernel
