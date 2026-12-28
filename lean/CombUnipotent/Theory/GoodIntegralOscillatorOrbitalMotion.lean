import CombUnipotent.Theory.GoodIntegralOscillatorOrbitalDense

/-! # The source group acts by pullback in aligned coordinates -/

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

def rotated (d : ClassicalGroup.Diagram S A U R l m n) (k : K n)
    (v : Model n) (g : S.G) :=
  (moved k (d.ambient.atPoint (1,g))).op v

theorem rotated_one (v : Model n) : rotated d k v 1 = v := by
  change (turnModel k).op ((d.ambient.atPoint 1).op ((turnModel k).op.symm v)) = v
  rw [d.ambient.one,ContinuousLinearEquiv.apply_symm_apply]

theorem rotated_mul (v : Model n) (g t : S.G) :
    rotated d k (rotated d k v t) g = rotated d k v (g*t) := by
  let w := (turnModel k).op
  change w ((d.ambient.atPoint (1,g)).op (w.symm
    (w ((d.ambient.atPoint (1,t)).op (w.symm v))))) =
      w ((d.ambient.atPoint (1,g*t)).op (w.symm v))
  rw [ContinuousLinearEquiv.symm_apply_apply,← d.ambient.mul,Prod.mk_mul_mk,one_mul]

theorem rotated_continuous (v : Model n) : Continuous (rotated d k v) :=
  (turnModel k).op.continuous.comp
    ((d.ambient.strong ((turnModel k).op.symm v)).comp (continuous_const.prodMk continuous_id))

def values (d : ClassicalGroup.Diagram S A U R l m n) (k : K n)
    (v : Model n) (g : S.G) (x : Analysis.Coord n) := rotated d k v g x

theorem jointly (v : Model n) : Measurable (Function.uncurry (values d k v)) := by
  have h := rotated_continuous (d := d) (k := k) v
  have hc := (SchwartzMap.toBoundedContinuousFunctionCLM ℂ (Analysis.Coord n) ℂ).continuous
  exact (((hc.comp h).comp continuous_fst).eval continuous_snd).measurable

theorem kept (D : Frame R.space) : Keeps D.X (rep R 1) := by
  rw [map_one]
  exact fun _ h ↦ h

def transport (a : Aligned D d.D₀.howe d.D₀.basis k) (g : S.G) :=
  SiegelDistribution.position _ (vertical a (kept D) (rep S g))

include a in
theorem preserves (g : S.G) (v : Analysis.Coord n → ℂ) :
    (∫ x, v ((transport a g).symm x)) = ∫ x, v x := by
  have he : |HalfDensity.jac (transport a g)| = 1 := by
    have hz := density_identity a (kept D) (rep S g) (map_one _)
    change ((Real.sqrt |HalfDensity.jac (transport a g)| : ℝ) : ℂ) = 1 at hz
    have hs := Complex.ofReal_eq_one.mp hz
    rw [← Real.sq_sqrt (abs_nonneg _),hs,one_pow]
  rw [HalfDensity.integral,abs_inv,he,inv_one,Complex.ofReal_one,one_mul]

include a h ph in
theorem pullback (g : S.G) (v : Model n) (x : Analysis.Coord n) :
    rotated d k v g x = v ((transport a g).symm x) := by
  have hy : Keeps D.Y (rep R 1) := by rw [map_one]; exact fun _ h ↦ h
  have hp : (moved k (d.ambient.atPoint (1,g))).Positive := by
    unfold Implementer.Positive
    rw [moved_value]
    exact source_positive h ph g
  have hh := horizontal a hy (rep S g)
  have h₀ := vertical a (kept D) (rep S g)
  have he := (moved k (d.ambient.atPoint (1,g))).unique_pos
    (SiegelDistribution.model _ h₀) (implemented d k 1 g) hp
    (SiegelDistribution.positive _ h₀ hh)
  rw [rotated,he,model_linear _ _ hh,
    density_identity a (kept D) (rep S g) (map_one _),one_mul]
  rfl

def motion (a : Aligned D d.D₀.howe d.D₀.basis k)
    (h : Appears S.sig A.sig U.sig r κ) (ph : d.Phases) (v : Model n) :
    Motion volume (values d k v) where
  p g := (transport a g).symm
  preserves := preserves a
  translate g t x := by
    rw [values,← pullback a h ph,rotated_mul]
    rfl
  jointly := jointly _

end Orbital
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
