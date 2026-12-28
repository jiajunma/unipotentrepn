import CombUnipotent.Theory.SiegelRankOneWeights

/-! # The rank-one comparison for the same registered Siegel problem -/

noncomputable section

namespace BMSZ.Theory.SiegelRankOne
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module

open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open QuotientDual StarExact Family Family.SiegelFactors
attribute [local instance] model_poly polynormable_quotient first_quotient full_smul
  dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable (P : SiegelProblem)

abbrev principal : Sections P.R := P.factors.series (first P.s)

/-- Classical inputs at rank one. The compact picture supplies ordinary
trigonometric polynomials, and the remaining fields concern the
Harish-Chandra equivalence on the given representations. -/
structure Data where
  source : ∀ i, Compact P.R (P.family.action i)
  target : Compact P.R (principal P).τ
  stable : ∀ i, (source i).Realizes
  globalization : Globalization source target
  circle : target.alg.Circle

variable {P} (H : Data P) (hc : P.s = .Cstar) (hk : P.xs.sum = 2)
  (hn : ∀ i, NoFixed P.family i)

include H hc hk hn

theorem upper : SiegelCharacter.Upper P.factors := by
  have ht := plain P hc hk
  have hs := fun i ↦ (H.source i).simple (H.stable i) (irreducible i ht)
  choose v hv using fun i ↦ extremal P.setup hc hk ht i (H.source i) (hn i)
  let B := P.factors.normalized (first P.s)
  have ht' := P.factors.natural (first P.s)
  have ho := SiegelCharacter.average_onto B ht'.continuous
    (fun t ↦ SiegelCharacter.scalar_is_real _
      (SiegelCharacter.quaternion_real _ (.inl hc) ht' t))
  have hd := (SiegelCharacter.boundary _ P.setup (Submodule.zero_mem _) ht' hc hk).2
  exact global_exact H.source H.target (SiegelCharacter.average B) H.globalization
    H.circle (thin B H.target) (SiegelCharacter.average_invariant B ht'.continuous hd)
    ho (bijective hc hk) hv hs

theorem rallis (Z : P.family.Residue (Lower P.xs)) : P.Rallis :=
  SiegelCharacter.of_upper P.factors Z hk P.setup hc (upper H hc hk hn)

end BMSZ.Theory.SiegelRankOne
