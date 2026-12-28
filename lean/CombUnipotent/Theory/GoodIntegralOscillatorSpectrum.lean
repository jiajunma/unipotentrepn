import CombUnipotent.Theory.GoodIntegralOscillatorFinite

/-! # A positive compact spectrum suffices for the quaternionic inducing parameters -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.SectionTen.Moment
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open

variable {S R : ClassicalGroup} {n : ℕ} {Ω : Oscillator (R.G × S.G) n}

/-- Only compact finite vectors are tested for invariance and positivity.
Continuity is measured in the original quotient topology. -/
structure Spectrum (Ω : Oscillator (R.G × S.G) n) (B : Positive.Form (Space Ω)) : Prop where
  cont : Continuous fun z : Space Ω × Space Ω ↦ B z.1 z.2
  invariant : ∀ g, ∀ x ∈ finite Ω, ∀ y ∈ finite Ω, B (residual Ω g x) (residual Ω g y) = B x y
  real : ∀ x ∈ finite Ω, (B x x).im = 0
  positive : ∀ x ∈ finite Ω, x ≠ 0 → 0 < (B x x).re

namespace Spectrum
variable {B : Positive.Form (Space Ω)} (h : Spectrum Ω B)
include h

theorem nonnegative : ∀ x, Positive.Nonnegative (B x x) := by
  apply Positive.extend h.cont (density Ω)
  intro x hx
  by_cases hz : x = 0
  · simp [hz,Positive.Nonnegative]
  exact ⟨(h.positive x hx hz).le,h.real x hx⟩

theorem invariant_all (g : R.G) (x y : Space Ω) :
    B (residual Ω g x) (residual Ω g y) = B x y := by
  let a := fun z : Space Ω × Space Ω ↦ B (residual Ω g z.1) (residual Ω g z.2)
  let b := fun z : Space Ω × Space Ω ↦ B z.1 z.2
  have ha : Continuous a := h.cont.comp
    (((residual Ω g).continuous.comp continuous_fst).prodMk
      ((residual Ω g).continuous.comp continuous_snd))
  have hb : Continuous b := h.cont
  have hd : Dense ((finite Ω : Set (Space Ω)) ×ˢ (finite Ω : Set (Space Ω))) :=
    (density Ω).prod (density Ω)
  have hp : (finite Ω : Set (Space Ω)) ×ˢ (finite Ω : Set (Space Ω)) ⊆
      {z | a z = b z} := fun _ hz ↦ h.invariant g _ hz.1 _ hz.2
  exact closure_minimal hp (isClosed_eq ha hb) (hd (x,y))

theorem kernel : B.ker = ⊥ := by
  have hc : IsClosed (B.ker : Set (Space Ω)) := by
    have he : (B.ker : Set (Space Ω)) = {x | (B x x).re = 0} :=
      Set.ext fun x ↦ (Positive.null_iff h.nonnegative x).symm
    rw [he]
    exact isClosed_eq (Complex.continuous_re.comp
      (h.cont.comp (continuous_id.prodMk continuous_id))) continuous_const
  have hs (g : R.G) (x) (hx : x ∈ B.ker) : residual Ω g x ∈ B.ker := by
    rw [← Positive.null_iff h.nonnegative,h.invariant_all]
    exact (Positive.null_iff h.nonnegative x).mpr hx
  let V : Invariant (residual Ω) := ⟨B.ker,hc,hs⟩
  let Z : Invariant (residual Ω) := ⟨⊥,isClosed_singleton,fun _ x hx ↦ by
    rw [Submodule.mem_bot] at hx ⊢
    rw [hx,map_zero]⟩
  let : UniformSpace (Space Ω) := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup (Space Ω) := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace (Space Ω) := complete Ω
  have hw := accepts_compact (dk := R.dk) (i := fun k ↦ (R.native.K.subtype k)⁻¹)
    (inverse_compact Ω)
  apply bot_unique
  refine closed_span (inverse_compact Ω) R.native.separates hw V Z ?_
  intro x hx hfin
  change x = 0
  by_contra hn
  exact (h.positive x hfin hn).ne' ((Positive.null_iff h.nonnegative x).mpr hx)

theorem unitary : UnitaryForm (fun g ↦ residual Ω g) B where
  continuous := h.cont
  hermitian := Positive.hermitian h.nonnegative
  positive x hx := by
    refine lt_of_le_of_ne (h.nonnegative x).1 fun e ↦ hx ?_
    have hz := (Positive.null_iff h.nonnegative x).mp e.symm
    rwa [h.kernel,Submodule.mem_bot] at hz
  invariant := h.invariant_all

theorem result (hh : FiniteHowe Ω) (hn : Nontrivial (Space Ω)) : Conclusion Ω :=
  ⟨hn,⟨_,h.unitary⟩,simple Ω hh h.unitary⟩

end Spectrum
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
