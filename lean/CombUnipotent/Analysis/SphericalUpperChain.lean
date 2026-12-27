import CombUnipotent.Analysis.SphericalUpperStep

/-!
# Successive simple reflections and the positive Mellin integral

The product measure follows the ordered root coordinates. Positivity
of the successive coroot evaluations is the reduced-word condition.
No formula or bound for the composed integral is assumed.
-/

noncomputable section
namespace BMSZ.Analysis.Positive.Bruhat
open Real MeasureTheory
open scoped ENNReal

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {B K : Subgroup G} [LocallyCompactSpace B]
  {D : ANCoordinates B K}
  [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {S : Seed D E}

namespace Root
variable (P : Root S)

def cost (ξ : E →L[ℝ] ℝ) := Shell.scale P.m P.n * ((1 + ξ P.v) / ξ P.v)

theorem cost_pos {ξ : E →L[ℝ] ℝ} (h : 0 < ξ P.v) : 0 < P.cost ξ := by
  unfold cost Shell.scale
  positivity

theorem integrate (ξ : E →L[ℝ] ℝ) (ε : ℝ) (x : G) :
    (∫⁻ z, ENNReal.ofReal (S.sectionValue ξ ε (P.factor z * x))) =
      (∫⁻ z : Shell.Space P.m P.n, ENNReal.ofReal (Shell.kernel (ξ P.v * ε) z)) *
      ENNReal.ofReal (S.sectionValue (P.transform ξ) ε x) := by
  let f (z : Shell.Space P.m P.n) := ENNReal.ofReal (Shell.kernel (ξ P.v * ε) z)
  have hm : Measurable f :=
    (continuous_const.mul Shell.height_cont).rexp.measurable.ennreal_ofReal
  have hp (z : Shell.Space P.m P.n) : 0 ≤ Shell.kernel (ξ P.v * ε) (P.change (D.β x) z) :=
    (exp_pos _).le
  let d := Shell.dim P.m P.n * P.α (S.H (D.β x))
  have he (z : Shell.Space P.m P.n) :
      ENNReal.ofReal (S.sectionValue ξ ε (P.factor z * x)) =
      f (P.change (D.β x) z) *
        (ENNReal.ofReal (exp (-d)) * ENNReal.ofReal (S.sectionValue (P.transform ξ) ε x)) := by
    rw [P.pointwise, mul_assoc, ENNReal.ofReal_mul (hp z), ENNReal.ofReal_mul (exp_pos _).le]
  simp_rw [he]
  rw [lintegral_mul_const _ (show Measurable (fun z ↦ f (P.change (D.β x) z)) from
    hm.comp (P.change_meas _)), ← lintegral_map hm (P.change_meas _),
    P.jac, lintegral_smul_measure, smul_eq_mul]
  have hh : ENNReal.ofReal (exp d) * ENNReal.ofReal (exp (-d)) = 1 := by
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, add_neg_cancel, exp_zero,
      ENNReal.ofReal_one]
  rw [mul_mul_mul_comm, hh, one_mul]

end Root

variable [MeasurableSpace G] [BorelSpace G]

/-- Ordered product w₁u₁(z₁)⋯wᵣuᵣ(zᵣ)x. In the open-cell application x
is distributed on the final compact coset. -/
def chain (ν : Measure G) : List (Root S) → Measure G
  | [] => ν
  | P :: ps => ((chain ν ps).prod volume).map
      (fun z : G × Shell.Space P.m P.n ↦ P.factor z.2 * z.1)

def regular (ξ : E →L[ℝ] ℝ) : List (Root S) → Prop
  | [] => True
  | P :: ps => 0 < ξ P.v ∧ regular (P.transform ξ) ps

omit [BorelSpace G] in
theorem sfinite (ν : Measure G) [SFinite ν] (ps : List (Root S)) :
    SFinite (chain ν ps) := by
  induction ps with
  | nil => exact inferInstanceAs (SFinite ν)
  | cons P ps ih =>
    rw [chain]
    infer_instance

theorem step (ν : Measure G) (P : Root S) (ps : List (Root S))
    (ξ : E →L[ℝ] ℝ) (ε : ℝ) :
    (∫⁻ x, ENNReal.ofReal (S.sectionValue ξ ε x) ∂chain ν (P::ps)) =
    (∫⁻ z : Shell.Space P.m P.n, ENNReal.ofReal (Shell.kernel (ξ P.v * ε) z)) *
      ∫⁻ x, ENNReal.ofReal (S.sectionValue (P.transform ξ) ε x) ∂chain ν ps := by
  have hm := (S.section_cont ξ ε).measurable.ennreal_ofReal
  have hp : Continuous (fun z : G × Shell.Space P.m P.n ↦ P.factor z.2 * z.1) :=
    (P.factor_cont.comp continuous_snd).mul continuous_fst
  rw [chain, lintegral_map hm hp.measurable, lintegral_prod (fun z : G × Shell.Space P.m P.n ↦
    ENNReal.ofReal (S.sectionValue ξ ε (P.factor z.2 * z.1))) (hm.comp hp.measurable).aemeasurable]
  simp_rw [P.integrate]
  rw [lintegral_const_mul _ ((S.section_cont _ _).measurable.ennreal_ofReal)]

theorem estimate (ν : Measure G) [IsProbabilityMeasure ν] (hν : ∀ᵐ x ∂ν, x ∈ K)
    (ps : List (Root S)) (ξ : E →L[ℝ] ℝ) (hr : regular ξ ps) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      (∫⁻ x, ENNReal.ofReal (S.sectionValue ξ ε x) ∂chain ν ps) ≤
        ENNReal.ofReal (C / ε ^ ps.length) := by
  induction ps generalizing ξ with
  | nil =>
    refine ⟨1, one_pos, fun ε _ _ ↦ ?_⟩
    have h : (fun x ↦ ENNReal.ofReal (S.sectionValue ξ ε x)) =ᵐ[ν] fun _ ↦ (1 : ℝ≥0∞) := by
      filter_upwards [hν] with x hx
      rw [show S.sectionValue ξ ε x = 1 from S.on_K ξ ε ⟨x,hx⟩, ENNReal.ofReal_one]
    rw [chain, lintegral_congr_ae h]
    simp
  | cons P ps ih =>
    obtain ⟨hp, hps⟩ := hr
    obtain ⟨C, hc, hC⟩ := ih (P.transform ξ) hps
    refine ⟨P.cost ξ * C, mul_pos (P.cost_pos hp) hc, fun ε he h₁ ↦ ?_⟩
    rw [step]
    refine (mul_le_mul' (Shell.estimate P.m P.n hp he h₁) (hC ε he h₁)).trans_eq ?_
    change ENNReal.ofReal (P.cost ξ / ε) * _ = _
    rw [← ENNReal.ofReal_mul (div_pos (P.cost_pos hp) he).le, List.length_cons, pow_succ]
    unfold Root.cost
    congr 1
    field_simp

end BMSZ.Analysis.Positive.Bruhat
