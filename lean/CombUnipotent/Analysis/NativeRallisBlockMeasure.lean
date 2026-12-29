import CombUnipotent.Analysis.NativeRallisBlockExistence

/-! # Parabolic measure, the half modulus and compact translation for arbitrary blocks -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical NNReal ENNReal
open StarExact StarExact.IntegralTests BMSZ.Analysis.SectionTen.Moment MeasureTheory QuotientDual Topology

namespace InductionStep
open BMSZ.Analysis.Positive
open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial
namespace ClassicalGroup

open Symplectic.Two
open OpenCell Compact Diagonal.Forms

variable {S A U R : ClassicalGroup} {l m n : ℕ}
variable {D D' : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D]
  [NormedAddCommGroup D'] [InnerProductSpace ℝ D'] [FiniteDimensional ℝ D']
  {A₀ : A.G →* (D →L[ℝ] D)} {B₀ : U.G →* (D' →L[ℝ] D')}
  {T : R.G →* ((D × D') →L[ℝ] (D × D'))}
  (C : MatrixCoordinates A A₀) (C' : MatrixCoordinates U B₀)
  (C₀ : MatrixCoordinates R T)

open scoped InnerProductSpace
open OpenCell.Induction
variable {s : Kind} {m₀ : A.G →* U.G}
  {F : BlockRow A U R s}
  {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

namespace BlockPlane
variable {C C' C₀} (p : BlockPlane C C' C₀ F m₀ Z)

open Cutoff
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv BlockPlane.locally_small BlockPlane.locally_large

include p in
theorem proper : IsProperMap T :=
  p.forms.proper_ambient p.space (p.splitCoordinates.middle p.space p.form)
    p.form p.splitCoordinates.image C₀.cont (C₀.finite F.phase.large).isCompact

def siegel : p.datum.Parabolic p.large :=
  p.forms.siegel p.space (p.splitCoordinates.isometry p.space p.form)
    (p.splitCoordinates.middle p.space p.form) p.form p.size p.diagonal
    p.splitCoordinates.image p.proper

theorem siegel_block (t : p.large) :
    p.siegel.A t = p.forms.block p.space (p.splitCoordinates.middle p.space p.form)
      p.diagonal t :=
  p.forms.siegel_block p.space (p.splitCoordinates.isometry p.space p.form)
    (p.splitCoordinates.middle p.space p.form) p.form p.size p.diagonal
    p.splitCoordinates.image p.proper t

def char (ψ : p.large →* ℂ) :=
  p.forms.induce p.space (p.splitCoordinates.middle p.space p.form) p.diagonal ψ

theorem char_cont {ψ : p.large →* ℂ} (hψ : Continuous ψ) : Continuous (p.char ψ) :=
  p.forms.induce_continuous p.space (p.splitCoordinates.middle p.space p.form)
    p.diagonal C₀.cont hψ

theorem decompose (x : R.G) : ∃ t : p.large, ∃ k, x = t * R.native.K.subtype k :=
  p.forms.iwasawa p.space (p.splitCoordinates.isometry p.space p.form)
    (p.splitCoordinates.middle p.space p.form) p.form p.size p.diagonal
    p.splitCoordinates.image.compactFull x

theorem haar (dp : Measure p.large) [dp.IsHaarMeasure] (ψ : p.large →* ℂ) (t : p.large)
    (u : p.large → ℝ≥0∞) (hu : Measurable u) :
    (∫⁻ x, u (x*t) ∂dp) =
      (‖p.char ψ t * p.char (reciprocal ψ) t‖₊ : ℝ≥0∞) * ∫⁻ x, u x ∂dp := by
  have ht := p.forms.proper_ambient p.space (p.splitCoordinates.middle p.space p.form)
    p.form p.splitCoordinates.image C₀.cont (C₀.finite F.phase.large).isCompact
  apply p.forms.normalized_haar p.space (p.splitCoordinates.isometry p.space p.form)
    (p.splitCoordinates.middle p.space p.form) p.form p.size p.diagonal
    p.splitCoordinates.image ht dp _ t u hu
  intro g
  rw [char,char,p.forms.induce_product p.space _ p.diagonal p.paper,
    Complex.norm_real,Real.norm_eq_abs,Diagonal.Forms.modulus,abs_abs]

theorem shift_exists : Nonempty (Shift p.large R.native.K.subtype R.dk) := by
  let d : Measure p.large := Measure.haar
  let : SecondCountableTopology p.large :=
    inferInstanceAs (SecondCountableTopology (p.large : Set R.G))
  let : MeasurableSpace (R.G ⧸ p.large) := _root_.borel _
  have : BorelSpace (R.G ⧸ p.large) := ⟨rfl⟩
  have : T2Space (R.G ⧸ p.large) := Iwasawa.hausdorff p.closed_large
  have : R.dg.IsMulRightInvariant := by rw [← Measure.inv_eq_self R.dg]; infer_instance
  let ψ : p.large →* ℂ := 1
  have hψ : Continuous ψ := continuous_const
  have hψ' : Continuous (reciprocal ψ) := continuous_const
  obtain ⟨δ,hδ,he⟩ := Iwasawa.canonical (c := p.char ψ * p.char (reciprocal ψ))
    p.closed_large continuous_subtypeVal p.decompose
    ((p.char_cont hψ).mul (p.char_cont hψ'))
  have hm : Iwasawa.Modulus δ d := by
    intro t u hu
    rw [he]
    exact p.haar d ψ t u hu
  exact hδ.borel_shift hm R.dk R.dg

def shift : Shift p.large R.native.K.subtype R.dk := Classical.choice p.shift_exists

theorem norm_exists {ψ : p.large →* ℂ} (hψ : Continuous ψ) :
    ∃ φ : R.G → ℝ≥0, Continuous φ ∧
      ∀ t : p.large, ∀ k : R.native.K, φ ((t : R.G)*k) = ‖p.char ψ t‖₊ := by
  obtain ⟨φ,h,he⟩ := Iwasawa.canonical p.closed_large continuous_subtypeVal p.decompose
    (p.char_cont hψ)
  refine ⟨φ,h.multiplier,fun t k ↦ ?_⟩
  change φ ((t : R.G) * R.native.K.subtype k) = _
  rw [h.covariant _ t.prop,h.one,mul_one,he]

end BlockPlane
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
