import CombUnipotent.Theory.GoodIntegralOscillatorOrbitalBound

/-! # Semipositivity of the actual Rallis integral, without a Howe hypothesis -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open


namespace Orbital
open SiegelDistribution
open SiegelSeed ClassicalSpace CompactFrame
open scoped SchwartzMap
attribute [local instance] locally σfinite inv
variable {S A U R : ClassicalGroup} {l m n : ℕ} {d : ClassicalGroup.Diagram S A U R l m n}
  {D : Frame R.space} {k : K n} {r κ : ℕ}
  (a : Aligned D d.D₀.howe d.D₀.basis k)
  (h : Appears S.sig A.sig U.sig r κ) (ph : d.Phases)

theorem rotated_dense (k : K n) :
    Dense ((turnModel k).op.symm '' (dominated n : Set (Model n))) := by
  intro x
  have hd := (dense n) ((turnModel k).op x)
  exact image_closure_subset_closure_image (turnModel k).op.symm.continuous
    ⟨_,hd,ContinuousLinearEquiv.symm_apply_apply _ _⟩

include a h ph in
theorem averaged (v : Model n) (hv : v ∈ dominated n) :
    Average.form d h ((turnModel k).op.symm v) ((turnModel k).op.symm v) =
      ((∫ x, square S.dg (values d k v) x : ℝ) : ℂ) := by
  rw [← disintegrate (motion a h ph v) (absolute_dominated a h ph v hv),
    Average.formula,SiegelVacuum.formula]
  simp_rw [coefficient]

include h ph in
theorem positive_form (D : Frame R.space) (u : Model n) :
    Positive.Nonnegative (Average.form d h u u) := by
  obtain ⟨k,a⟩ := aligned D d.D₀.howe d.D₀.basis
  refine Positive.extend (Average.cont d h) (rotated_dense k) ?_ u
  rintro _ ⟨v,hv,rfl⟩
  rw [averaged a h ph v hv]
  exact ⟨integral_nonneg fun _ ↦ square_nonneg _,rfl⟩

include h ph in
theorem haar (D : Frame R.space) (x : Space d.ambient) :
    Positive.Nonnegative (Average.haar d h x x) := by
  obtain ⟨u,rfl⟩ := (relations (Symplectic.source d.ambient)).mkQ_surjective x
  exact positive_form h ph D u

end Orbital
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
