import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Rotation invariance of the parameter ball

Integrals on the compact ball use the restriction of Euclidean volume.
Every nonempty relatively open subset has positive volume, even when the
chosen point is on the boundary. The rotation argument also works on a
one dimensional real space.
-/

noncomputable section
namespace BMSZ.Howe.Radial
open MeasureTheory MeasureTheory.Measure Metric Set
open scoped InnerProductSpace

variable {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
  [MeasurableSpace A] [BorelSpace A] [FiniteDimensional ℝ A]

abbrev Ball (A : Type*) [NormedAddCommGroup A] (r : ℝ) := ↥(closedBall (0 : A) r)

def measure (A : Type*) [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [MeasurableSpace A] [BorelSpace A] [FiniteDimensional ℝ A] (r : ℝ) : Measure (Ball A r) :=
  Measure.comap Subtype.val volume

variable (A) (r : ℝ)

theorem finite : IsFiniteMeasure (measure A r) := by
  constructor
  rw [measure, comap_subtypeVal_apply measurableSet_closedBall, image_univ, Subtype.range_val]
  exact (isCompact_closedBall _ _).measure_lt_top

theorem full_support (hr : 0 < r) : (measure A r).IsOpenPosMeasure := by
  constructor
  intro U hU hn
  obtain ⟨V, ho, rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨x, hx⟩ := hn
  have hm : x.val ∈ closure (ball (0 : A) r) := by
    rw [closure_ball _ hr.ne']
    exact x.prop
  have hv : (V ∩ ball (0 : A) r).Nonempty := (_root_.mem_closure_iff.mp hm) V ho hx
  rw [measure, comap_subtypeVal_apply measurableSet_closedBall]
  apply ne_of_gt
  refine lt_of_lt_of_le ((ho.inter isOpen_ball).measure_pos volume hv) (measure_mono ?_)
  rintro y ⟨hy, hb⟩
  exact ⟨⟨y, ball_subset_closedBall hb⟩, hy, rfl⟩

variable {A}

theorem rotate (g : A ≃ₗᵢ[ℝ] A) (f : A → ℂ) :
    (∫ x : Ball A r, f (g x) ∂measure A r) = ∫ x : Ball A r, f x ∂measure A r := by
  have e : g ⁻¹' closedBall (0 : A) r = closedBall (0 : A) r := by
    ext x
    simp [mem_closedBall]
  have h := g.measurePreserving.setIntegral_preimage_emb
    g.toMeasurableEquiv.measurableEmbedding f (closedBall 0 r)
  rw [e] at h
  rw [measure, integral_subtype_comap measurableSet_closedBall (fun x ↦ f (g x)),
    integral_subtype_comap measurableSet_closedBall f]
  exact h

theorem dense_ball {U : Set A} (h : Dense U) (hr : 0 < r) :
    Dense ((Subtype.val : Ball A r → A) ⁻¹' U) := by
  intro x
  rw [_root_.mem_closure_iff]
  intro s hs hx
  obtain ⟨V, ho, rfl⟩ := isOpen_induced_iff.mp hs
  have hm : x.val ∈ closure (ball (0 : A) r) := by
    rw [closure_ball _ hr.ne']
    exact x.prop
  obtain ⟨y, ⟨hy, hb⟩, hu⟩ := h.inter_open_nonempty _ (ho.inter isOpen_ball)
    ((_root_.mem_closure_iff.mp hm) V ho hx)
  exact ⟨⟨y, ball_subset_closedBall hb⟩, hy, hu⟩

end BMSZ.Howe.Radial
