import CombUnipotent.Theory.WavefrontGermVertical

/-! # Absolute convergence of the Lie algebra constant term on Schwartz tests -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {N : Module.End ℂ (middle C P)} {ys : DualPart} {s : Kind}
  {zs : DualPart} {L G : Type} [Group L] [Group G]

variable {ν : Measure (Vertical C P)} {b : ℕ}

omit [FiniteDimensional ℂ V] in
theorem one_add_decay (φ : SchwartzMap (Chart V) ℂ) (d : ℕ) :
    ∃ B : ℝ, ∀ x, (1 + ‖x‖)^d * ‖φ x‖ ≤ B := by
  refine ⟨2^d * ((Finset.Iic (d,0)).sup fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) φ,
    fun x ↦ ?_⟩
  simpa using SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (d,0))
    (k := d) (n := 0) le_rfl le_rfl φ x

theorem Haar.integrable (H : Haar ν b) (φ : SchwartzMap (Chart V) ℂ) (x : Chart V)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    Integrable (fun v ↦ φ (t⁻¹ • act x v)) ν := by
  obtain ⟨d,hd⟩ := H.decay
  obtain ⟨A,hA,ha⟩ := H.proper x
  obtain ⟨B,hB⟩ := one_add_decay φ d
  have hm : Measurable (fun v : Vertical C P ↦ φ (t⁻¹ • act x v)) :=
    φ.continuous.measurable.comp ((H.measurable x).const_smul t⁻¹)
  refine (hd.const_mul (A^d * B)).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun v ↦ ?_)
  simp only [weight,← div_eq_mul_inv]
  rw [le_div_iff₀ (by positivity),mul_comm]
  have hinv : 1 ≤ t⁻¹ := (one_le_inv₀ ht).mpr ht'
  have h : 1 + ‖chart v.R‖ ≤ A * (1 + ‖t⁻¹ • act x v‖) := by
    rw [norm_smul,norm_inv,Real.norm_of_nonneg ht.le]
    exact (ha v).trans (mul_le_mul_of_nonneg_left (add_le_add_right
      (le_mul_of_one_le_left (norm_nonneg _) hinv) _) hA)
  have h' := pow_le_pow_left₀ (by positivity) h d
  rw [mul_pow] at h'
  exact (mul_le_mul_of_nonneg_right h' (norm_nonneg _)).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hB _) (by positivity))

end BMSZ.Theory.WavefrontRow.Incidence.Germs
