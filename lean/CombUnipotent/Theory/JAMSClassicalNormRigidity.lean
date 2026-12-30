import CombUnipotent.Theory.JAMSClassicalNormBound

/-! # Rigidity of the classical half-neutral norm -/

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

theorem classical_norm_le {s : Signature} {xs : DualPart} (ho : DualOrbit xs (Counting.root
    s.kind)) (hd : s.dim = orbitDim xs (Counting.root s.kind)) :
    (∑ i : Fin (s.dim / 2), ((Neutral.values xs).getD i.val 0) ^ 2) ≤ (∑ i : Fin (s.dim / 2),
      (family s.kind).twiceRho s.dim i.val ^ 2) := by
  by_contra h
  have hlt := lt_of_not_ge h
  obtain ⟨he, hk⟩ := (classical_norm_extremal ho hd).mp hlt.le
  rw [he] at hlt
  exact (not_lt_of_ge (principal_parameter_square s hk).le) hlt

theorem classical_norm_rigidity {s : Signature} {xs : DualPart} (ho : DualOrbit xs (Counting.root
    s.kind)) (hd : s.dim = orbitDim xs (Counting.root s.kind)) :
    (∑ i : Fin (s.dim / 2), ((Neutral.values xs).getD i.val 0) ^ 2) = (∑ i : Fin (s.dim / 2),
      (family s.kind).twiceRho s.dim i.val ^ 2) ↔ xs = principalRows (s.dim / 2) (.classical
      s.kind) ∧ (s.kind ≠ .M ∨ s.dim = 0) := by
  constructor
  · intro h
    exact (classical_norm_extremal ho hd).mp h.ge
  · rintro ⟨he, hk⟩
    rw [he]
    exact principal_parameter_square s hk

theorem classical_norm_strict {s : Signature} {xs : DualPart} (ho : DualOrbit xs (Counting.root
    s.kind)) (hd : s.dim = orbitDim xs (Counting.root s.kind)) :
    (∑ i : Fin (s.dim / 2), ((Neutral.values xs).getD i.val 0) ^ 2) < (∑ i : Fin (s.dim / 2),
      (family s.kind).twiceRho s.dim i.val ^ 2) ↔ xs ≠ principalRows (s.dim / 2) (.classical
      s.kind) ∨ (s.kind = .M ∧ 0 < s.dim) := by
  classical
  rw [← not_le, classical_norm_extremal ho hd]
  constructor
  · intro h
    by_cases e : xs = principalRows (s.dim / 2) (.classical s.kind)
    · right
      refine ⟨?_, ?_⟩
      · by_contra hm
        exact h ⟨e, Or.inl hm⟩
      · apply Nat.pos_of_ne_zero
        intro hz
        exact h ⟨e, Or.inr hz⟩
    · exact Or.inl e
  · intro hright hleft
    rcases hright with hne | ⟨hm, hp⟩
    · exact hne hleft.1
    · rcases hleft.2 with hk | hk
      · exact hk hm
      · exact (Nat.ne_of_gt hp) hk

end BMSZ.Theory.Paper.JAMS.Family
