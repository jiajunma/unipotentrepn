import CombUnipotent.Theory.JAMSClassicalStringNorm

/-! # Extremal strings of the even orthogonal and symplectic parameters -/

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

theorem orthogonal_tail_bound {xs : DualPart} (hord : xs.SortedGE) (hp : ∀ i ∈ xs, 0 < i) (hl : 2 ≤
    xs.length) :
    NeutralSquare.norm xs ≤ rhoNorm (xs.sum - 1) ∧ (rhoNorm (xs.sum - 1) ≤ NeutralSquare.norm xs
      → xs = [xs.sum - 1, 1]) := by
  cases xs with
  | nil => simp at hl
  | cons a t =>
    have ha : 0 < a := hp a (by simp)
    have ht : ∀ i ∈ t, 0 < i := by
      intro i hi
      exact hp i (by simp [hi])
    have htpos : 0 < t.length := by
      simp only [List.length_cons] at hl
      omega
    have hsum : 0 < t.sum := positive_tail ht htpos
    have htwo := orthogonal_two_row_bound ha hsum
    have hbound := htwo.1
    constructor
    · rw [List.sum_cons, norm_cons]
      have hnt := norm_le t
      omega
    · intro h
      rw [List.sum_cons, norm_cons] at h
      have htlen : t.length ≤ 1 := by
        by_contra hnot
        have hlen : 2 ≤ t.length := by omega
        have hnlt := norm_lt ht hlen
        omega
      cases t with
      | nil => simp at hsum
      | cons b bs =>
        cases bs with
        | nil =>
          have hb : 0 < b := ht b (by simp)
          have hba : b ≤ a := by
            simpa [List.sortedGE_iff_pairwise] using hord
          have h' : rhoNorm (a + b - 1) ≤ rhoNorm a + rhoNorm b := by
            simpa [string_norm_single] using h
          have hor := (orthogonal_two_row_bound ha hb).2 h'
          have hb1 : b = 1 := by
            rcases hor with ha1 | hb1'
            · omega
            · exact hb1'
          subst b
          simp
        | cons c cs =>
          simp only [List.length_cons] at htlen
          omega

theorem orthogonal_dual_length {xs : DualPart} (ho : DualOrbit xs .D) (hs : 0 < xs.sum) :
    2 ≤ xs.length := by
  by_contra h
  have hl : xs.length ≤ 1 := by omega
  have he : xs = [xs.sum] := positive_parts_singleton hl hs
  obtain ⟨a, rfl⟩ : ∃ a, xs = [a] := ⟨xs.sum, he⟩
  have ha : a % 2 = 0 := by simpa using ho.size
  have hp : [a].count a % 2 = 0 := ho.pairs a ha
  simp at hp

theorem single_string_rigidity {xs : DualPart} (hp : ∀ i ∈ xs, 0 < i) (h : rhoNorm xs.sum ≤
    NeutralSquare.norm xs) :
    xs = if xs.sum = 0 then [] else [xs.sum] := by
  by_cases hz : xs.sum = 0
  · rw [if_pos hz]
    exact string_zero_size hp hz
  · rw [if_neg hz]
    apply positive_parts_singleton
    · by_contra hlen
      have hl : 2 ≤ xs.length := by omega
      have hlt := norm_lt hp hl
      omega
    · omega

theorem principal_rho_square (s : Signature) (hm : s.kind ≠ .M) :
    2 * (∑ i : Fin (s.dim / 2), (family s.kind).twiceRho s.dim i.val ^ 2) = NeutralSquare.norm
      (principalRows (s.dim / 2) (.classical s.kind)) := by
  rw [← paired_neutral_square _ (principal_parameter_rank s)]
  apply congrArg (fun z : ℤ ↦ 2 * z)
  apply Finset.sum_congr rfl
  intro i _
  rw [principal_shift s hm i.val i.isLt]

theorem even_symplectic_model (s : Signature) (hm : s.kind = .M) :
    ∃ t : Signature, t.kind = .C ∧ t.dim = s.dim ∧ family t.kind = family s.kind := by
  have h : s.p = s.q := by
    simpa [hm, BMSZ.Analysis.RootDensity.Valid] using s.valid
  refine ⟨⟨.C, s.p, s.q, h⟩, rfl, rfl, ?_⟩
  rw [hm]
  rfl

end BMSZ.Theory.Paper.JAMS.Family
