import CombUnipotent.Theory.JAMSPrincipalList

/-! # The orthogonal and symplectic coordinates and the metaplectic exception -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Orbit BMSZ.Counting.ComplexGroups
open BMSZ.Analysis BMSZ.Analysis.RootDensity BMSZ.Analysis.SectionTen.InductionStep
open DualPart
open BMSZ.Counting.Roots (principalRows)

theorem principal_orthogonal_entry (s : Signature) (hk : s.kind = .B ∨ s.kind = .D ∨ s.kind =
    .Dstar) (i : ℕ) (hi : i < s.dim / 2) :
    (Neutral.values (principalRows (s.dim / 2) (.classical s.kind))).getD i 0 = (s.dim : ℤ) - 2
      - 2 * i := by
  rw [neutral_principal_entry (principal_positives (s.dim / 2) s.kind) i]
  have hv := s.valid
  rcases hk with e | e | e <;>
    simp [e, BMSZ.Analysis.RootDensity.Valid, Signature.dim] at hv hi ⊢ <;> omega

theorem principal_symplectic_entry (s : Signature) (hk : s.kind = .C ∨ s.kind = .Cstar) (i : ℕ) (hi
    : i < s.dim / 2) :
    (Neutral.values (principalRows (s.dim / 2) (.classical s.kind))).getD i 0 = (s.dim : ℤ) - 2
      * i := by
  have hv := s.valid
  rcases hk with e | e <;>
    rw [neutral_principal_entry (principal_positives (s.dim / 2) s.kind) i] <;>
      simp [e, BMSZ.Analysis.RootDensity.Valid, Signature.dim] at hv hi ⊢ <;> omega

theorem metaplectic_principal_mismatch (s : Signature) (hk : s.kind = .M) (hp : 0 < s.dim) :
    (Neutral.values (principalRows (s.dim / 2) (.classical s.kind))).getD 0 0 = (s.dim : ℤ) - 1
      ∧ (Neutral.values (principalRows (s.dim / 2) (.classical s.kind))).getD 0 0 ≠ (family
      s.kind).twiceRho s.dim 0 := by
  have hv := s.valid
  simp only [neutral_principal_entry (principal_positives (s.dim / 2) s.kind) 0]
  simp [hk, BMSZ.Analysis.RootDensity.Valid, Signature.dim,
    BMSZ.Theory.Paper.JAMS.family, twiceRho] at hv hp ⊢
  omega

end BMSZ.Theory.Paper.JAMS.Family
