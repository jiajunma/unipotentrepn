import CombUnipotent.Analysis.SphericalRootsSubmersion

/-! # The compact-center equation and its lifting near the identity -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots
open RootDensity Real Polar Polar.Tangent Topology Filter

variable {R : Signature} {m n : ℕ} {o : Order R n}
  {G H B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [NormedRing B] [NormedAlgebra ℝ B] [FiniteDimensional ℝ B]
  {K : Subgroup H} {A : Axis G R} {T : Frame R m K B}

namespace FrameCenter

omit [IsTopologicalGroup H] in
theorem fixed (k : K) (he : Adapted.select m o (Probe.chart T (k : H)) = 0) (t) :
    action R m t (T.chart k) = T.chart k := by
  have hs : T.chart k ∈ compact R m := (T.read_mem (T.skew k)).1
  have hh (i : R.Positive) : T.chart k (.inl (.inl (.inr i))) = 0 := by
    obtain ⟨j,rfl⟩ := o.surjective i
    exact (mul_eq_zero.mp (show (2:ℝ)⁻¹ * T.chart k (.inl (.inl (.inr (o j)))) = 0 from
      congrFun he j)).resolve_left (by norm_num)
  funext i
  rcases i with (((i|i)|i)|i)
  · simp [action,← hs.1,hh]
  · simp [action,hh]
  · rfl
  · rfl

omit [IsTopologicalGroup G] in
theorem all (g : G) (t : Coord R.rank)
    (h : ∀ᶠ r : ℝ in 𝓝 0, Commute (A.a (r • t)) g) : Commute (A.a t) g := by
  obtain ⟨j,hj⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually h).exists
  have hn : (j:ℝ) + 1 ≠ 0 := by positivity
  simpa only [← Realization.powers,Nat.cast_succ,smul_smul,mul_one_div_cancel hn,one_smul] using
    hj.pow_left (j+1)

variable (V : Realization A T)

theorem near : ∀ᶠ k in 𝓝 (1 : H), ∀ g : G, V.proj g = k → k ∈ K →
    Adapted.select m o (Probe.chart T k) = 0 →
    ∀ s : ℝ, Commute (A.a (s • height R)) g := by
  obtain ⟨U,hu,h1,hi⟩ := T.chart_inj
  obtain ⟨W,hw,hj⟩ := V.local_inj
  filter_upwards [hu.mem_nhds h1] with k hk
  intro g hg hk' he s
  let t := s • height R
  let f := fun r : ℝ ↦ (A.a (r • t))⁻¹ * g * A.a (r • t)
  have hf : Continuous f := by
    have ha := A.cont.comp (show Continuous (fun r : ℝ ↦ r • t) by fun_prop)
    exact (ha.inv.mul continuous_const).mul ha
  have hz : f 0 = g := by simp [f,A.zero]
  have hn : Tendsto (V.proj ∘ f) (𝓝 0) (𝓝 k) := by
    simpa only [Function.comp_apply,hz,hg] using (V.continuous.comp hf).tendsto 0
  have hy : Tendsto (fun r ↦ f r * g⁻¹) (𝓝 0) (𝓝 1) := by
    simpa only [hz,mul_inv_cancel] using (hf.tendsto 0).mul_const g⁻¹
  apply all g t
  filter_upwards [hn.eventually (eventually_mem_set.mpr (hu.mem_nhds hk)),
    hy.eventually (eventually_mem_set.mpr hw)] with r hu' hw'
  have hc : T.chart (V.proj (f r)) = T.chart k := by
    rw [show V.proj (f r) = V.proj ((A.a (r • t))⁻¹ * g * A.a (r • t)) from rfl,
      ← Realization.z,V.scale,Realization.z,hg]
    exact fixed (⟨k,hk'⟩ : K) he _
  have hp : V.proj (f r) = k := hi hu' hk hc
  have hq : f r * g⁻¹ = 1 :=
    hj hw' (mem_of_mem_nhds hw) (by rw [map_mul,map_inv,hp,hg,mul_inv_cancel,map_one])
  have hl : (A.a (r • t))⁻¹ * g * A.a (r • t) = g := mul_inv_eq_one.mp hq
  rw [mul_assoc,inv_mul_eq_iff_eq_mul] at hl
  exact hl.symm

end FrameCenter
end BMSZ.Analysis.Positive.ClassicalRoots
