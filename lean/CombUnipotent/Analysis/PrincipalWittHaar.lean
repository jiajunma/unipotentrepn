import CombUnipotent.Analysis.PrincipalWittChart

/-!
# Haar measure and the modular character of the doubled-root AN
-/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Plane.Data
open MeasureTheory MeasureTheory.Measure Real Polar BMSZ.Analysis.Positive
open scoped ENNReal

variable {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {B K : Subgroup G} (D : Data B K d) [MeasurableSpace B] [BorelSpace B]

def left (t : ℝ) (x : Coord d) (p : Chart d) : Chart d :=
  (t+p.1,exp (-(2*p.1)) • x+p.2)

theorem preserving (t : ℝ) (x : Coord d) : MeasurePreserving (left t x) := by
  have h : MeasurePreserving (fun s : ℝ ↦ t+s) volume volume :=
    ⟨measurable_const_add _, map_add_left_eq_self _ _⟩
  refine h.skew_product (g := fun s y ↦ exp (-(2*s)) • x+y) ?_ ?_
  · exact (show Continuous (fun p : Chart d ↦ exp (-(2*p.1)) • x+p.2) by fun_prop).measurable
  · exact Filter.Eventually.of_forall fun _ ↦ map_add_left_eq_self _ _

def db : Measure B := volume.map D.chart

theorem invariant : IsMulLeftInvariant D.db where
  map_mul_left_eq_self b := by
    obtain ⟨⟨t,x⟩,rfl⟩ := D.onto b
    have h : (D.param (t,x) * ·) ∘ D.chart = D.chart ∘ left t x := by
      ext1 p
      exact D.product _ _ _ _
    rw [db,Measure.map_map (measurable_const_mul _) D.chart.continuous.measurable,h,
      ← Measure.map_map D.chart.continuous.measurable (preserving t x).measurable,
      (preserving t x).map_eq]

instance isHaar : IsHaarMeasure D.db where
  toIsMulLeftInvariant := D.invariant
  toIsFiniteMeasureOnCompacts := IsFiniteMeasureOnCompacts.map volume D.chart
  open_pos U hU h := by
    rw [db,Measure.map_apply D.chart.continuous.measurable hU.measurableSet]
    exact (hU.preimage D.chart.continuous).measure_ne_zero _ (h.preimage D.chart.surjective)

omit [IsTopologicalGroup G] in
theorem integral (f : B → ℝ) (hf : Continuous f) (hs : HasCompactSupport f) :
    (∫ b, f b ∂D.db) = ∫ t : ℝ, ∫ x : Coord d, f (D.param (t,x)) := by
  have hc : Continuous (f ∘ D.chart) := hf.comp D.chart.continuous
  have h : HasCompactSupport (f ∘ D.chart) := by
    refine HasCompactSupport.intro
      ((show IsCompact (tsupport f) from hs).image D.chart.symm.continuous) ?_
    intro p hp
    by_contra ht
    exact hp ⟨D.chart p,subset_closure ht,D.chart.symm_apply_apply _⟩
  have hi : Integrable (f ∘ D.chart)
      ((volume : Measure ℝ).prod (volume : Measure (Coord d))) :=
    hc.integrable_of_hasCompactSupport h
  rw [db,integral_map D.chart.continuous.measurable.aemeasurable hf.aestronglyMeasurable]
  exact integral_prod _ hi

theorem right (b : B) (f : B → ℝ) (hf : Continuous f) (hs : HasCompactSupport f) :
    (∫ a, f (a*b) ∂D.db) = exp (2*d*(D.coord b).1) * ∫ a, f a ∂D.db := by
  have hs' : HasCompactSupport (fun a ↦ f (a*b)) := by
    refine HasCompactSupport.intro
      ((show IsCompact (tsupport f) from hs).image (continuous_id.mul (continuous_const (y := b⁻¹)))) ?_
    intro a ha
    by_contra h
    exact ha ⟨a*b,subset_closure h,mul_inv_cancel_right a b⟩
  obtain ⟨⟨s,y⟩,rfl⟩ := D.onto b
  rw [D.integral (fun a ↦ f (a*D.param (s,y)))
    (hf.comp (continuous_id.mul continuous_const)) hs',D.coord_param,D.integral f hf hs]
  have h (t : ℝ) :
      (∫ x : Coord d, f (D.param (t,x) * D.param (s,y))) =
        exp (2*d*s) * ∫ x : Coord d, f (D.param (t+s,x)) := by
    simp_rw [D.product]
    rw [Roots.dilate volume (2*s) y (fun x ↦ f (D.param (t+s,x)))]
    simp only [Coord,Module.finrank_pi,Fintype.card_fin,← exp_natCast_mul]
    ring_nf
  simp_rw [h]
  rw [integral_const_mul]
  exact congrArg (exp (2*d*s) * ·) (integral_add_right_eq_self
    (fun t ↦ ∫ x : Coord d, f (D.param (t,x))) s)

variable [LocallyCompactSpace B]

theorem modulus (b : B) :
    (modularCharacter b : ℝ) = exp (2*d*(D.coord b).1) := by
  obtain ⟨f,hs,hf,h₁⟩ := exists_continuous_nonneg_pos (1 : B)
  have h : 0 < ∫ a, f a ∂D.db :=
    f.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hs hf h₁
  exact mul_right_cancel₀ h.ne'
    ((ANCoordinates.shifted D.db f f.continuous hs b).symm.trans (D.right b f f.continuous hs))

theorem half (g : G) : D.iwasawa.weight g = exp (d * (D.coord g).1) := by
  have h : D.iwasawa.weight g ^ 2 = exp (d * (D.coord g).1) ^ 2 := by
    rw [D.iwasawa.weight_sq,D.modulus,D.height,sq,← exp_add]
    ring_nf
  exact le_antisymm (le_of_sq_le_sq h.le (exp_pos _).le)
    (le_of_sq_le_sq h.ge (D.iwasawa.weight_pos _).le)

end BMSZ.Analysis.Principal.Model.Plane.Data
