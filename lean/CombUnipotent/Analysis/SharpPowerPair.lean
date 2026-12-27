import CombUnipotent.Analysis.SharpPowerBounds

/-! # The positive spherical coefficient attains the predicted source order -/

noncomputable section
namespace BMSZ.Analysis.Sharp
open RootDensity Polar MeasureTheory
open Real (exp exp_pos exp_add exp_le_exp)
open scoped Classical

open BMSZ.Analysis.Positive BMSZ.Analysis.Positive.ClassicalRoots
open SectionTen.InductionStep Principal.Model
variable (A : ClassicalGroup) {s : ℝ}

abbrev Sections (A : ClassicalGroup) := C(compactPart A,ℂ)

def principal (A : ClassicalGroup) (s : ℝ) : A.G →* (Sections A →L[ℂ] Sections A) :=
  (action (nativePicture A) s).comp A.native.cover.proj

def dualPairing : Pairing (Sections A) (Sections A) := Frame.pair (haarK A)

theorem principal_continuous (s : ℝ) (f : Sections A) : Continuous fun g ↦ principal A s g f :=
  (transform_continuous (nativePicture A) s f).comp A.native.cover.cont

theorem principal_paired (s : ℝ) :
    QuotientDual.Paired (principal A s) (principal A (2-s)) (dualPairing A) := by
  have h := paired (nativePicture A) s
  refine ⟨h.continuous,h.left,h.right,fun g x y ↦ ?_⟩
  simpa only [principal,dualPairing,MonoidHom.comp_apply,map_inv] using h.adjoint (A.native.cover.proj g) x y

theorem principal_apply (s : ℝ) (g : A.G) (f : Sections A) (k : compactPart A) :
    principal A s g f k = (multiplierAt A s g k : ℂ) *
      f ((nativePicture A).κ (k*A.native.cover.proj g)) := rfl

def sphericalCoeff (A : ClassicalGroup) (s : ℝ) (g : A.G) :=
  dualPairing A (principal A s g 1) 1

theorem spherical_eq (s : ℝ) (g : A.G) :
    sphericalCoeff A s g = ((∫ k, multiplierAt A s g k ∂haarK A : ℝ) : ℂ) := by
  rw [sphericalCoeff,dualPairing,Frame.pair_apply,← integral_complex_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
  simp only [principal_apply,one_apply,mul_one]

theorem spherical_positive (s : ℝ) (g : A.G) :
    sphericalCoeff A s g = (‖sphericalCoeff A s g‖ : ℂ) := by
  have hp : 0 ≤ ∫ k, multiplierAt A s g k ∂haarK A :=
    integral_nonneg fun _ ↦ (exp_pos _).le
  rw [spherical_eq,Complex.norm_real,Real.norm_of_nonneg hp]

theorem spherical_attains (hs : 0 ≤ s) :
    Attains A (order A s) (sphericalCoeff A s) := by
  refine attains_of_lower zero_lt_one zero_le_one fun g _ ↦ ?_
  have h : Continuous (multiplierAt A s g) := (multiplier_cont _ _).comp
    (continuous_subtypeVal.mul continuous_const)
  have hi := h.integrable_of_hasCompactSupport (μ := haarK A) (HasCompactSupport.of_compactSpace _)
  rw [one_mul,spherical_eq,Complex.norm_real]
  refine le_trans ?_ (le_abs_self _)
  simpa using integral_mono (integrable_const _) hi (multiplier_lower A hs g)

end BMSZ.Analysis.Sharp
