import CombUnipotent.Theory.GoodIntegralOscillatorLadderIntegral

/-! # A real Cartan criterion on the source group alone -/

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
open Ladder
open SiegelDistribution
open SiegelSeed ClassicalSpace CompactFrame
open scoped SchwartzMap
attribute [local instance] locally σfinite inv
variable {S A U R : ClassicalGroup} {l m n : ℕ} {d : ClassicalGroup.Diagram S A U R l m n}
  {D : SiegelSeed.Frame R.space} {k : K n} {r κ : ℕ}
  (a : SiegelDistribution.Aligned D d.D₀.howe d.D₀.basis k)
  (h : Appears S.sig A.sig U.sig r κ) (ph : d.Phases)

def matrix (a : SiegelDistribution.Aligned D d.D₀.howe d.D₀.basis k) (g : S.G) :=
  (transport a g).symm

include a h ph in
theorem from_source (g : S.G) : Pullback (operator d k g) (matrix a g) :=
  pullback a h ph g

def traced (a : SiegelDistribution.Aligned D d.D₀.howe d.D₀.basis k)
    (h : Appears S.sig A.sig U.sig r κ) (ph : d.Phases)
    {B : Ladder.Frame n} {t : Fin n → ℝ} (z : ℝ → S.G) (hz : Continuous z)
    (ho : ∀ x, matrix a (z 0) x = x)
    (hv : ∀ x r, HasDerivAt (fun s ↦ matrix a (z s) x)
      (velocity B t (matrix a (z r) x)) r) : Flow (nullSpace d k) B t where
  p s := matrix a (z s)
  zero := ho
  diff := hv
  action s u := rotated d k u (z s)
  apply s := pullback a h ph (z s)
  continuous u := (rotated_continuous u).comp hz
  congruent s := congruent (z s)

def RealFactors (a : SiegelDistribution.Aligned D d.D₀.howe d.D₀.basis k) : Prop :=
  ∀ g : S.G, ∃ l c r : S.G, g = l * c * r ∧
    (∀ v w, dot (matrix a l v) (matrix a l w) = dot v w) ∧
    (∀ v w, dot (matrix a r v) (matrix a r w) = dot v w) ∧
    ∃ (B : Ladder.Frame n) (t : Fin n → ℝ), Axis B t (matrix a c) ∧
      ∃ z : ℝ → S.G, Continuous z ∧ (∀ x, matrix a (z 0) x = x) ∧
        ∀ x r, HasDerivAt (fun s ↦ matrix a (z s) x)
          (velocity B (fun i ↦ Ladder.tanh (t i)) (matrix a (z r) x)) r

include a h ph in
theorem decompose (hf : RealFactors a) : Decomposes d k := by
  intro g
  obtain ⟨l,c,r,rfl,hl,hr,B,t,ha,z,hz,ho,hv⟩ := hf g
  refine ⟨ha.factors (from_source a h ph c) (from_source a h ph l)
    (from_source a h ph r) hl hr (congruent l) (congruent r) relation_closed
    (traced a h ph z hz ho hv) ?_⟩
  intro u
  change rotated d k u (l*c*r) = rotated d k (rotated d k (rotated d k u r) c) l
  rw [rotated_mul,rotated_mul,mul_assoc]

end Orbital
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
