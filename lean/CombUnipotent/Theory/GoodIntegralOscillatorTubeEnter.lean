import CombUnipotent.Theory.GoodIntegralOscillatorTubePicture

/-! # Passage to first derivatives of actual compact vectors -/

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


namespace Tube
open Module ClassicalGroup.Family
open SiegelBarrier (Simple Stable Coefficient)
open Fischer Fischer.Skew Fischer.Skew.Compact Fischer.Skew.Compact.Casimir
open ClassicalGroup.Family.SiegelFactors

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ} {L : Sections R}
  {B : ScalarSection u ψ L} {n : ℕ}

namespace Picture
variable {D : Picture B n} (T : Types D) {x y : Fin n → ℤ} {i : Fin n}

theorem monotone {V W : Submodule ℂ L.X} (h : V ≤ W) :
    SiegelBarrier.first L V ≤ SiegelBarrier.first L W := by
  apply Submodule.span_mono
  rintro z ⟨v,hv,hw⟩
  exact ⟨v,h hv,hw⟩

theorem ordered (b : Bool) (h : Antitone x) : Antitone (sign b x) := by
  cases b
  · exact h
  exact Casimir.order h

variable (rows : D.Rows) (boosts : D.Boosts)
include T rows boosts

theorem enter (b : Bool) (hx : Antitone x) (hy : Antitone y) (ha : Arrow x y i) (c : ℤ) :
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
    (monotone hv' (boosts b a i p hp.skew))

end Picture
end Tube
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
