import CombUnipotent.Theory.SiegelSymActionTransforms

/-! # Every nonzero stable subspace contains its highest generator -/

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
open Fischer.Motion
open scoped Matrix
open Tube (generated contains generated_le stable_generated finite_generated)
open Skew (Entries row)

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ} {L : Sections R}
  {B : ScalarSection u ψ L} {n : ℕ}

namespace Picture
variable (D : Picture B n)

variable (b : Bool) (a : ℤ)

theorem generator (h : D.Congruences) (h' : D.ViaCongruence)
    {p : Polynomials n} {x : Fin n → ℤ} (hp : Model p x)
    {W : Submodule ℂ L.X} (hw : W ≤ generated L (D.embed b a p))
    (hs : Stable L W) (hn : W ≠ ⊥) : D.embed b a p ∈ W := by
  obtain ⟨v,hv,hv'⟩ := W.ne_bot_iff.mp hn
  obtain ⟨q,hq,rfl⟩ := D.generated_map h' b a p (hw hv)
  have hq' : q ≠ 0 := fun he ↦ hv' (by rw [he,map_zero])
  obtain ⟨M,hu,hm⟩ := detects hq hq'
  have ht : transform b M q ∈ W.comap (D.embed b a) := D.stable_matrix h b a M hu hs hv
  have he : transform b M q ∈ space n := symmetric _ (sym_transforms b hp.sym hq)
  exact detect' (D.congruence_rows h b a W hs) hp ht he hm

end Picture

end BMSZ.Theory.SiegelSymSpectrum
