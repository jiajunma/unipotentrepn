import CombUnipotent.Annihilator.RecoverSymbol
import CombUnipotent.Annihilator.Growth
import CombUnipotent.Theory.MixedBoundFilteredAscending
import CombUnipotent.Theory.MixedBoundNormalGrowth

/-! # Strictness of the annihilator variety for a prime ideal -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV.PBW
open BMSZ.Theory.MixedBound BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.Moment
open BMSZ.Analysis.SectionTen.InductionStep Module MvPolynomial
open scoped Classical Pointwise

variable {R 𝔤 : Type} [Ring R] [Algebra ℂ R] [AddCommGroup 𝔤] [Module ℂ 𝔤] (P : PBW 𝔤 R)
    {I J : TwoSidedIdeal R}


theorem growth_of_subset {n : ℕ} (h : P.variety I ⊆ P.variety J) (hg : Growth J n) :
    Growth I n := by
  refine (growth_iff_dimension P.filt I).mpr fun k a ha ↦
    (growth_iff_dimension P.filt J).mp hg k a ?_
  exact fun p hp ↦ ha p (fun y hy ↦ hp y (P.zeroes_subset h hy))

/-- The least growth exponent of the quotient by I. -/
def dimension (I : TwoSidedIdeal R) : ℕ := Nat.find (finite_growth P.filt I)

theorem dimension_le {n : ℕ} : P.dimension I ≤ n ↔ Growth I n :=
  ⟨fun h ↦ (Nat.find_spec (finite_growth P.filt I)).raise h,Nat.find_min' _⟩

theorem dimension_mono (h : P.variety I ⊆ P.variety J) : P.dimension I ≤ P.dimension J :=
  P.dimension_le.mpr (P.growth_of_subset h (P.dimension_le.mp le_rfl))

theorem dimension_lt (hp : BMSZ.Theory.MixedBound.Prime I) (h : I < J) (hj : J ≠ ⊤) :
    P.dimension J < P.dimension I := by
  have : IsNoetherianRing R := noetherian P.filt
  obtain ⟨e,he,hg⟩ := drop hp h hj (P.dimension_le.mp le_rfl)
  exact lt_of_le_of_lt (P.dimension_le.mpr hg) he

/-- Strictness needs primeness of the smaller ideal only. No orbit
classification or hypothesis on the central character is used. -/
theorem strict_variety (hp : BMSZ.Theory.MixedBound.Prime I) (h : I < J) (hj : J ≠ ⊤) :
    P.variety J ⊂ P.variety I :=
  ⟨P.antitone h.le,fun hs ↦ (P.dimension_lt hp h hj).not_ge (P.dimension_mono hs)⟩

end BMSZ.Counting.Continuation.AV.PBW
