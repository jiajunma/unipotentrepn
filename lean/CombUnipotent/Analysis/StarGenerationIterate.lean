import CombUnipotent.Analysis.StarGenerationLower

/-! # Successive approximation by kernels of increasing decay -/

noncomputable section
namespace BMSZ.Analysis.StarExact.Decay.Weight
open MeasureTheory Filter Topology QuotientDual

variable {G X : Type*} [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
  {dg : Measure G} {w : G → ℝ} (W : Weight dg w)
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [ContinuousSMul ℂ X] {a : G → X}

theorem approx {n : ℕ} {p : Seminorm ℂ X} (h : ∀ x, p x ≤ 1 → x ∈ closure (W.ball a n))
    {x : X} {c : ℝ} (hc : 0 < c) (hx : p x ≤ c) {U : Set X} (hu : U ∈ 𝓝 0) :
    ∃ (y : X) (f : G → ℂ), y ∈ U ∧ f ∈ Rapid dg w ∧ (∀ g, ‖f g‖ ≤ c * W.size n g) ∧
      Represents dg a f (x-y) := by
  have hnorm : ‖(c : ℂ)‖ = c := by rw [Complex.norm_real,Real.norm_of_nonneg hc.le]
  have h₀ := h ((c : ℂ)⁻¹ • x) (by
    rwa [map_smul_eq_mul,norm_inv,hnorm,inv_mul_le_iff₀ hc,mul_one])
  have hcont : Continuous fun y : X ↦ x - (c : ℂ) • y := by fun_prop
  have hn : ∀ᶠ y in 𝓝 ((c : ℂ)⁻¹ • x), x - (c : ℂ) • y ∈ U :=
    hcont.continuousAt.preimage_mem_nhds (by
      rw [smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hc.ne'),sub_self]
      exact hu)
  obtain ⟨y,⟨f,hf,hf',he⟩,hy⟩ := ((mem_closure_iff_frequently.mp h₀).and_eventually hn).exists
  refine ⟨_,fun g ↦ (c:ℂ) * f g,hy,?_,?_,?_⟩
  · simpa only [zero_mul,add_zero] using rapid_linear W.continuous W.one_le hf hf (c:ℂ) 0
  · intro g
    rw [norm_mul,hnorm]
    exact mul_le_mul_of_nonneg_left (hf' g) hc.le
  · rw [sub_sub_cancel]
    simpa only [zero_smul,zero_mul,add_zero] using he.linear he (c:ℂ) 0

variable [FirstCountableTopology X]

theorem series
    (h : ∀ n, ∃ p : Seminorm ℂ X, Continuous p ∧ ∀ x, p x ≤ 1 → x ∈ closure (W.ball a n))
    (x : X) :
    ∃ (b : ℕ → ℝ) (f : ℕ → G → ℂ) (y : ℕ → X),
      Summable b ∧ (∀ n, f n ∈ Rapid dg w) ∧ (∀ n g, ‖f n g‖ ≤ b n * W.size n g) ∧
      y 0 = x ∧ Tendsto y atTop (𝓝 0) ∧ ∀ n, Represents dg a (f n) (y n - y (n+1)) := by
  choose p hp hq using h
  obtain ⟨U,hU⟩ := (𝓝 (0:X)).exists_antitone_basis
  let b (n : ℕ) := (p 0 x + 1) * (1/2:ℝ)^n
  have hb (n) : 0 < b n := mul_pos (add_pos_of_nonneg_of_pos (apply_nonneg _ _) one_pos)
    (pow_pos (by norm_num) n)
  let B (n : ℕ) := {z : X // p n z ≤ b n}
  have hs (n : ℕ) (z : B n) :
      ∃ (z' : B (n+1)) (f : G → ℂ), z'.val ∈ U n ∧ f ∈ Rapid dg w ∧
        (∀ g, ‖f g‖ ≤ b n * W.size n g) ∧ Represents dg a f (z.val-z'.val) := by
    obtain ⟨y,f,⟨hy,hy'⟩,he⟩ := W.approx (hq n) (hb n) z.prop
      (inter_mem (hU.mem n) (Seminorm.ball_mem_nhds (hp (n+1)) (hb (n+1))))
    exact ⟨⟨y,((p _).mem_ball_zero.mp hy').le⟩,f,hy,he⟩
  choose step f hu hf hf' he using hs
  let seq (n : ℕ) : B n := Nat.rec (motive := B) ⟨x,by
    simp only [b,pow_zero,mul_one]; exact le_add_of_nonneg_right one_pos.le⟩ step n
  have hl : Tendsto (fun n ↦ (seq (n+1)).val) atTop (𝓝 0) :=
    hU.tendsto fun n ↦ hu n (seq n)
  exact ⟨b,fun n ↦ f n (seq n),fun n ↦ (seq n).val,
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).mul_left _,fun n ↦ hf n _,fun n ↦ hf' n _,rfl,
    (tendsto_add_atTop_iff_nat 1).mp hl,fun n ↦ he n (seq n)⟩

end BMSZ.Analysis.StarExact.Decay.Weight
