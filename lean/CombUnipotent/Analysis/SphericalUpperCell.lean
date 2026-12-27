import CombUnipotent.Analysis.SphericalUpperFlag

/-!
# Compact integration from open-cell Haar coordinates

Compare the global B K factorization with the open B N⁻ M chart on a
conull set. The scalar weight on the compact projection is determined
by right translation of left Haar measure on B.
-/

noncomputable section
namespace BMSZ.Analysis.Positive
open Real MeasureTheory RootDensity

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {B K : Subgroup G} [LocallyCompactSpace B] [CompactSpace K]
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace B] [BorelSpace B]
  [MeasurableSpace K] [BorelSpace K]
  (D : ANCoordinates B K) (dg : Measure G) (db : Measure B) (dk : Measure K)
  (ν : Measure G)

/-- Raw integration coordinates on the conull open cell.
Here ν is the pushforward of the ordered negative root coordinates and
the compact factor. It need not itself be a Haar measure on G. -/
def OpenHaar {G : Type*} [Group G] [MeasurableSpace G]
    {B : Subgroup G} [MeasurableSpace B] (dg : Measure G) (db : Measure B)
    (ν : Measure G) : Prop :=
  ∃ c : ℝ, 0 < c ∧ dg = ENNReal.ofReal c •
    (ν.prod db).map (fun z : G × B ↦ (z.2 : G) * z.1)

variable [SecondCountableTopology B] [SecondCountableTopology K]
  [dg.IsHaarMeasure] [dg.IsMulRightInvariant] [db.IsHaarMeasure]
  [dk.IsHaarMeasure] [IsProbabilityMeasure dk]

theorem ANCoordinates.compact_mean [SFinite ν] (ho : OpenHaar dg db ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : K → ℝ, Continuous f →
      (∫ k, f k ∂dk) = C * ∫ x, D.weight x ^ 2 * f (D.κ x) ∂ν := by
  obtain ⟨c, hc, h⟩ := D.integral dg db dk
  obtain ⟨d, hd, hdg⟩ := ho
  refine ⟨d/c, div_pos hd hc, fun f hf ↦ ?_⟩
  obtain ⟨u, hs, hp, h₁⟩ := exists_continuous_nonneg_pos (1 : B)
  have hu : 0 < ∫ b, u b ∂db :=
    u.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hs hp h₁
  let F := D.test u f
  let m (z : G × B) := (z.2 : G) * z.1
  have hm : Measurable m :=
    ((continuous_subtypeVal.comp continuous_snd).mul continuous_fst).measurable
  have hF : Continuous F := D.test_cont u.continuous hf
  have hS : HasCompactSupport F := by simpa only [mul_one] using D.test_support hs f 1
  have hi : Integrable F dg := hF.integrable_of_hasCompactSupport hS
  rw [hdg, integrable_smul_measure (ENNReal.ofReal_pos.mpr hd).ne' ENNReal.ofReal_ne_top] at hi
  have he := h F hF hS
  have h₀ (k : K) : (∫ b : B, F (b*k) ∂db) = (∫ b, u b ∂db) * f k := by
    simp only [F, ANCoordinates.test, D.read_β, D.read_κ, integral_mul_const]
  have h₂ (x : G) : (∫ b : B, F (b*x) ∂db) =
      (∫ b, u b ∂db) * (D.weight x^2 * f (D.κ x)) := by
    simp only [F, ANCoordinates.test, D.left_β, D.left_κ, integral_mul_const,
      ANCoordinates.shifted db u u.continuous hs, D.weight_sq]
    ring
  rw [hdg, integral_smul_measure, ENNReal.toReal_ofReal hd.le, smul_eq_mul,
    integral_map hm.aemeasurable hF.aestronglyMeasurable,
    integral_prod (fun z : G × B ↦ F (m z)) (hi.comp_measurable hm)] at he
  simp only [m, h₀, h₂, integral_const_mul] at he
  apply mul_left_cancel₀ (mul_pos hc hu).ne'
  rw [mul_assoc, ← he]
  field_simp

end BMSZ.Analysis.Positive
