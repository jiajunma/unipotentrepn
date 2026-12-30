import CombUnipotent.Theory.JAMSClassicalNormComparison

/-! # The sharp bound and the metaplectic square defect -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Orbit BMSZ.Counting.ComplexGroups
open BMSZ.Analysis BMSZ.Analysis.RootDensity BMSZ.Analysis.SectionTen.InductionStep
open DualPart
open BMSZ.Counting.Roots (principalRows)
open BMSZ.Theory.Paper.JAMS.NeutralSquare

theorem classical_norm_extremal {s : Signature} {xs : DualPart} (ho : DualOrbit xs (Counting.root
    s.kind)) (hd : s.dim = orbitDim xs (Counting.root s.kind)) :
    (∑ i : Fin (s.dim / 2), (family s.kind).twiceRho s.dim i.val ^ 2) ≤ (∑ i : Fin (s.dim / 2),
      ((Neutral.values xs).getD i.val 0) ^ 2) ↔ xs = principalRows (s.dim / 2) (.classical
      s.kind) ∧ (s.kind ≠ .M ∨ s.dim = 0) := by
  constructor
  · intro h
    by_cases hm : s.kind = .M
    · have he : s.dim = 0 := by
        by_contra hn
        exact (not_lt_of_ge h) (metaplectic_square_gap ho hd hm (Nat.pos_of_ne_zero hn))
      exact ⟨empty_principal_norm ho hd hm he, Or.inr he⟩
    · refine ⟨principal_norm_extreme ho hd ?_, Or.inl hm⟩
      have a := paired_neutral_square xs (classical_parameter_length ho hd)
      have b := principal_rho_square s hm
      omega
  · rintro ⟨he, hk⟩
    rw [he]
    exact (principal_parameter_square s hk).ge

theorem classical_string_bound {s : Signature} {xs : DualPart} (ho : DualOrbit xs (Counting.root
    s.kind)) (hd : s.dim = orbitDim xs (Counting.root s.kind)) :
    NeutralSquare.norm xs ≤ NeutralSquare.norm (principalRows (s.dim / 2) (.classical s.kind))
      := by
  by_contra h
  have hlt := lt_of_not_ge h
  have he := principal_norm_extreme ho hd hlt.le
  rw [he] at hlt
  exact (lt_irrefl _) hlt

theorem metaplectic_square_defect {s : Signature} {xs : DualPart} (ho : DualOrbit xs (Counting.root
    s.kind)) (hd : s.dim = orbitDim xs (Counting.root s.kind)) (hm : s.kind = .M) :
    (s.dim : ℤ) * ((s.dim : ℤ) + 1) ≤ 2 * ((∑ i : Fin (s.dim / 2), (family s.kind).twiceRho
      s.dim i.val ^ 2) - (∑ i : Fin (s.dim / 2), ((Neutral.values xs).getD i.val 0) ^ 2)) := by
  have hs : xs.sum = s.dim := by
    simpa [hm, Counting.root, orbitDim] using hd.symm
  have a := norm_le xs
  rw [hs] at a
  have c := paired_neutral_square xs (classical_parameter_length ho hd)
  have d := metaplectic_rho_square s hm
  rw [string_square_successor] at d
  omega

end BMSZ.Theory.Paper.JAMS.Family
