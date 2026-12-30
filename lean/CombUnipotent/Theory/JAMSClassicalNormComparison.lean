import CombUnipotent.Theory.JAMSClassicalOrbitNorm

/-! # Equality in the neutral string bound and the metaplectic gap -/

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

theorem metaplectic_square_gap {s : Signature} {xs : DualPart} (ho : DualOrbit xs (Counting.root
    s.kind)) (hd : s.dim = orbitDim xs (Counting.root s.kind)) (hm : s.kind = .M) (hp : 0 < s.dim)
    :
    (∑ i : Fin (s.dim / 2), ((Neutral.values xs).getD i.val 0) ^ 2) < (∑ i : Fin (s.dim / 2),
      (family s.kind).twiceRho s.dim i.val ^ 2) := by
  have hs : xs.sum = s.dim := by
    simpa [hm, Counting.root, orbitDim] using hd.symm
  have a := norm_le xs
  rw [hs] at a
  have b := positive_string_increment hp
  have c := paired_neutral_square xs (classical_parameter_length ho hd)
  have d := metaplectic_rho_square s hm
  omega

theorem orthogonal_small_square {n : ℕ} (hn : n ≤ 2) :
    (∑ i : Fin (n / 2), Family.orthogonal.twiceRho n i.val ^ 2) = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  have hi := i.isLt
  have e : Family.orthogonal.twiceRho n i.val = 0 := by
    change (n : ℤ) - 2 - 2 * (i.val : ℤ) = 0
    omega
  rw [e]
  simp

theorem empty_principal_norm {s : Signature} {xs : DualPart} (ho : DualOrbit xs (Counting.root
    s.kind)) (hd : s.dim = orbitDim xs (Counting.root s.kind)) (hm : s.kind = .M) (he : s.dim = 0)
    :
    xs = principalRows (s.dim / 2) (.classical s.kind) := by
  have hs := dual_sum_principal ho hd
  simp [hm, he, principalRows] at hs ⊢
  exact string_zero_size ho.positive hs

theorem principal_norm_extreme {s : Signature} {xs : DualPart} (ho : DualOrbit xs (Counting.root
    s.kind)) (hd : s.dim = orbitDim xs (Counting.root s.kind)) (h : NeutralSquare.norm
    (principalRows (s.dim / 2) (.classical s.kind)) ≤ NeutralSquare.norm xs) :
    xs = principalRows (s.dim / 2) (.classical s.kind) := by
  have hs := dual_sum_principal ho hd
  have hpos : ∀ d ∈ principalRows (s.dim / 2) (.classical s.kind), 0 < d :=
    fun d hd ↦ (BMSZ.Counting.Roots.principal_rows_parity _ _ d hd).1
  cases e : s.kind
  all_goals rw [e] at ho hs h hpos
  all_goals
    first
    | refine even_orthogonal_shape ho (r := s.dim / 2) ?_ h
      by_cases hr : s.dim / 2 = 0 <;> simp [principalRows, hr] at hs <;> omega
    | refine principal_single_shape ho.positive ?_ hpos hs h
      by_cases hr : s.dim / 2 = 0 <;> simp [principalRows, hr]

end BMSZ.Theory.Paper.JAMS.Family
