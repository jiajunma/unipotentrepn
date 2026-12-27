import CombUnipotent.Analysis.OpenCellGeometryKernelBundle

/-! # Compactly supported scalar sections suffice to produce the chart atlas -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Kernel
open ContDiff Filter Topology
open scoped Classical

variable {I Y Y₀ V : Type*} [TopologicalSpace Y₀] [T2Space Y₀]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {pr : Y → Y₀}

namespace Bundle
variable (P : Bundle pr I V)

def bump (v : V) : ContDiffBump v := ⟨1,2,one_pos,by norm_num⟩

def β (v x : V) : ℂ := (bump v x : ℂ)

theorem β_smooth (v : V) : ContDiff ℝ ∞ (β v) :=
  Complex.ofRealCLM.contDiff.comp (bump v).contDiff

theorem β_supported (v : V) : HasCompactSupport (β v) :=
  (bump v).hasCompactSupport.comp_left Complex.ofReal_zero

def cutoff (i : I × V) (y : Y₀) : ℂ :=
  if y ∈ P.U i.1 then β i.2 (P.z i.1 y) else 0

omit [T2Space Y₀] in
theorem cover_bumps (y : Y₀) : ∃ i : I × V, ∀ᶠ t in 𝓝 y, P.cutoff i t = 1 := by
  obtain ⟨i,hy⟩ := P.cover y
  let v := P.z i y
  refine ⟨(i,v),?_⟩
  have hu := (P.isOpen i).mem_nhds hy
  have hc := (P.coord i).continuousAt hu
  filter_upwards [hu,hc (Metric.closedBall_mem_nhds v (bump v).rIn_pos)] with x hx ht
  change P.z i x ∈ Metric.closedBall v (bump v).rIn at ht
  simp [cutoff,hx,β,(bump v).one_of_mem_closedBall ht]

theorem smooth_bumps (i : I × V) (j : I) :
    ContDiff ℝ ∞ (fun t ↦ P.cutoff i (pr (P.lift j t)) *
      β i.2 (P.z i.1 (pr (P.lift j t)))) := by
  have h := P.local_smooth i.1 (fun _ ↦ 1) (fun _ _ _ ↦ contDiffAt_const)
    (show HasCompactSupport (fun x ↦ β i.2 x * β i.2 x) from (β_supported i.2).mul_right) ((β_smooth i.2).mul (β_smooth i.2)) j
  simp only [extend,one_mul] at h
  simpa only [cutoff,ite_mul,zero_mul] using h

variable {F : Type*} [AddCommGroup F] [Module ℂ F] [UniformSpace F]

/-- The section space contains smooth compactly supported sections with
the prescribed bundle transformation law. -/
def Contains (ev : Y → F →L[ℂ] ℂ) : Prop :=
  ∀ s, P.Smooth s → CompactOver pr s → ∃ f, ∀ y, ev y f = s y

def atlas (ev : Y → F →L[ℂ] ℂ)
    (sep : ∀ f g, (∀ y, ev y f = ev y g) → f = g) (h : P.Contains ev) :
    Atlas pr ev (I × V) V where
  z i := P.z i.1
  lift i := P.lift i.1
  cutoff := P.cutoff
  α i y := P.cutoff i (pr y) * P.factor i.1 y
  test i := β i.2
  bump i y := P.cutoff i y * β i.2 (P.z i.1 y)
  scalar i f := by
    have hs : HasCompactSupport (fun x ↦ β i.2 x * f x) := (β_supported i.2).mul_right
    have hd := (β_smooth i.2).mul f.smooth'
    obtain ⟨u,hu⟩ := h _ (P.smooth_extension i.1 hs hd) (P.supported i.1 _ hs)
    refine ⟨u,fun y ↦ ?_⟩
    rw [hu]
    by_cases hy : pr y ∈ P.U i.1
    · simp [extend,cutoff,hy]
      ring
    · simp [extend,cutoff,hy]
  separate := sep
  retract i y hy := P.target i.1 y (by
    by_contra hn
    exact hy (by simp [cutoff,hn]))
  test_smooth i := β_smooth _
  test_compact i := β_supported _
  bump_eq _ _ := rfl
  bump_smooth i j := P.smooth_bumps i j.1
  cover y := by
    obtain ⟨i,hi⟩ := P.cover_bumps y
    refine ⟨i,?_⟩
    filter_upwards [hi] with v hv
    have hm : v ∈ P.U i.1 := by
      by_contra hn
      simp [cutoff,hn] at hv
    simp [cutoff,hm] at hv
    simp [cutoff,hm,hv]

omit [T2Space Y₀] in
theorem transition_eval_aux {E : Type*} [AddCommGroup E] [Module ℂ E]
    (s : Y → E) (ht : ∀ x y, pr x = pr y → s x = P.C x y • s y)
    (i : I × V) (y : Y) :
    (P.cutoff i (pr y) * P.factor i.1 y) • s (P.lift i.1 (P.z i.1 (pr y))) =
      P.cutoff i (pr y) • s y := by
  by_cases hy : pr y ∈ P.U i.1
  · rw [mul_smul,factor,← ht y _ (P.target i.1 _ hy).symm]
  · simp [cutoff,hy]

theorem transition_eval {E : Type*} [AddCommGroup E] [Module ℂ E]
    {ev : Y → F →L[ℂ] ℂ}
    (sep : ∀ f g, (∀ y, ev y f = ev y g) → f = g) (h : P.Contains ev)
    (s : Y → E) (ht : ∀ x y, pr x = pr y → s x = P.C x y • s y)
    (i : I × V) (y : Y) :
    (P.atlas ev sep h).α i y • s ((P.atlas ev sep h).lift i ((P.atlas ev sep h).z i (pr y))) =
      (P.atlas ev sep h).cutoff i (pr y) • s y :=
  P.transition_eval_aux s ht i y

end Bundle
end BMSZ.Analysis.OpenCell.Kernel
