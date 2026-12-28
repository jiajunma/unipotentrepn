import CombUnipotent.Theory.SiegelSymSpectrumPicture

/-! # From the Casimir passage to a derivative in the section space -/

noncomputable section

namespace BMSZ.Theory.SiegelSymSpectrum
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace
open GoodIntegral.OscillatorChoice.Rallis
open GoodIntegral.OscillatorChoice
attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open

open Module ClassicalGroup.Family
open SiegelBarrier (Simple Stable Coefficient Weight)
open Fischer SiegelSymmetric SiegelCongruence SiegelSymCasimir
open Skew.Compact (Adjacent liftWeight)
open ClassicalGroup.Family.SiegelFactors
open Tube (star)

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ} {L : Sections R}
  {B : ScalarSection u ψ L} {n : ℕ}

namespace Picture
variable {D : Picture B n} (T : Types D) {x y : Fin n → ℤ} {i : Fin n}

theorem ordered (b : Bool) (h : Antitone x) : Antitone (sign b x) := by
  cases b
  · exact h
  exact SiegelSymCasimir.order h

variable {d : ℕ} (rows : D.Rows) (boosts : D.Boosts d)
include T rows boosts

theorem enter (b : Bool) (hx : Antitone x) (hy : Antitone y) (ha : Arrow (offset n d b) x y i) (c : ℤ) :
    Coefficient L (T.label (sign b x)) (T.label (sign b y)) c := by
  obtain ⟨a,p,q,hp,hq,hd⟩ := ha
  have hv := (T.vector b x hx a p hp).1
  have hw := T.vector b y hy a q hq
  let V := SiegelBarrier.first L (T.label (sign b x))
  have hv' : ℂ ∙ D.embed b a p ≤ T.label (sign b x) :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv)
  have hs : Stable L V := SmallD.stable_first (T.simple _ (ordered b hx)).stable
  refine ⟨_,hw.1,hw.2,V.smul_mem _ ?_⟩
  exact hd (V.comap (D.embed b a)) (rows _ _ _ hs)
    (Tube.Picture.monotone hv' (boosts b a i p hp.sym))

end Picture

end BMSZ.Theory.SiegelSymSpectrum
