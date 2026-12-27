import CombUnipotent.Analysis.Haar
import CombUnipotent.Analysis.OpenCellInductionMap

/-! # An integrable inverse power of the matrix height in Lemma 7.6 -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Induction
open MeasureTheory Real

variable {G V : Type*} [MeasurableSpace G] {dg : Measure G}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {n : ℕ} {J : Coord n → ℝ} {a b ν : ℝ}

def height (A : G → V →L[ℝ] V) (g : G) : ℝ := 1 + ‖A g‖

omit [MeasurableSpace G] in
theorem height_pos (A : G → V →L[ℝ] V) (g) : 0 < height A g :=
  add_pos_of_pos_of_nonneg one_pos (norm_nonneg _)

/-- Only one expanding singular direction for each Cartan coordinate is used.
No restriction on compact or zero rank factors is needed. -/
def Expands (T : Cartan dg J) (A : G → V →L[ℝ] V) : Prop :=
  ∀ g i, ∃ x : V, ‖x‖ = 1 ∧ ‖A g x‖ = exp |T.coord g i|

theorem expands_of_cartan {A : G → V →L[ℝ] V} {T : Cartan dg J}
    (h : ∀ g, ∃ (L R : V ≃ₗᵢ[ℝ] V) (D : V →L[ℝ] V), (∀ x, A g x = L (D (R x))) ∧
      ∀ i, ∃ x, ‖x‖ = 1 ∧ D x = exp |T.coord g i| • x) : Expands T A := by
  intro g i
  obtain ⟨L,R,D,hg,hd⟩ := h g
  obtain ⟨x,hx,he⟩ := hd i
  exact ⟨R.symm x,by simp [hx],by
    rw [hg,R.apply_symm_apply,L.norm_map,he,norm_smul,hx,mul_one,Real.norm_of_nonneg
      (exp_pos _).le]⟩

theorem Expands.mass_le {A : G → V →L[ℝ] V} {T : Cartan dg J}
    (h : Expands T A) (g) : exp (mass (T.coord g)) ≤ height A g ^ n := by
  rw [mass,Real.exp_sum]
  have he : height A g ^ n = ∏ _i : Fin n, height A g := by simp
  rw [he]
  apply Finset.prod_le_prod₀ (fun _ _ ↦ (exp_pos _).le)
  intro i _
  obtain ⟨x,hx,hg⟩ := h g i
  rw [← hg]
  exact ((A g).le_opNorm x).trans (by rw [hx,mul_one]; unfold height; linarith)

theorem Expands.volume {A : G → V →L[ℝ] V} {T : Cartan dg J}
    (h : Expands T A) (hm : Measurable (height A)) (D : Density a b ν J) (hb : 0 ≤ b)
    {k : ℕ} (hk : 2 * a * ν + 1 ≤ k) :
    Integrable (fun g ↦ (height A g ^ (n*k))⁻¹) dg := by
  apply T.decay D.nonneg _ ((hm.pow_const _).inv.aestronglyMeasurable)
    (d := 1) one_pos (A := 1) zero_le_one 0 (fun t ↦ -(k:ℝ) * mass t)
    (by unfold mass; fun_prop) _ D.C
  · intro t
    refine (mul_le_mul_of_nonneg_left (D.upper t) (exp_pos _).le).trans ?_
    rw [mul_left_comm,← exp_add]
    apply mul_le_mul_of_nonneg_left _ D.pos.le
    apply exp_le_exp.mpr
    unfold rho
    linarith [mul_le_mul_of_nonneg_right hk (mass_nonneg t),mul_nonneg hb (moment_nonneg t)]
  · intro g
    rw [Pi.inv_apply,norm_inv,Real.norm_of_nonneg (pow_nonneg (height_pos _ _).le _),
      neg_mul,Real.exp_neg,Real.exp_natCast_mul,pow_mul]
    simp only [poly,pow_zero,mul_one,one_mul]
    exact inv_anti₀ (pow_pos (exp_pos _) k)
      (pow_le_pow_left₀ (exp_pos _).le (h.mass_le g) k)

end BMSZ.Analysis.OpenCell.Induction
