import CombUnipotent.Theory.JAMSClassicalNormExtrema

/-! # The extreme partitions and the metaplectic comparison value -/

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

theorem even_orthogonal_shape {xs : DualPart} (ho : DualOrbit xs .D) {r : ℕ} (hs : xs.sum = 2*r) (h
    : NeutralSquare.norm (if r=0 then [] else [2*r-1,1]) ≤ NeutralSquare.norm xs) :
    xs = if r=0 then [] else [2*r-1,1] := by
  by_cases hr : r = 0
  · have hxs : xs = [] := string_zero_size ho.positive (by omega)
    simp [hr, hxs]
  · have hl : 2 ≤ xs.length := orthogonal_dual_length ho (by omega)
    have ht := (orthogonal_tail_bound ho.sorted ho.positive hl).2
    rw [if_neg hr, norm_cons, string_norm_single, zero_string_norm.2, add_zero] at h
    have hxs : xs = [xs.sum - 1, 1] := ht (by simpa [hs] using h)
    simpa [hr, hs] using hxs

theorem principal_single_shape {xs : DualPart} (hp : ∀ i ∈ xs, 0 < i) {ys : DualPart} (hy :
    ys.length ≤ 1) (hpos : ∀ i ∈ ys, 0 < i) (hs : xs.sum = ys.sum) (h : NeutralSquare.norm ys ≤
    NeutralSquare.norm xs) :
    xs = ys := by
  have he : NeutralSquare.norm ys = rhoNorm ys.sum := by
    cases ys with
    | nil =>
        rw [norm_nil]
        simpa using (zero_string_norm.1).symm
    | cons a rest =>
        cases rest with
        | nil =>
            simpa using string_norm_single a
        | cons b rest' =>
            simp only [List.length_cons] at hy
            omega
  have hx : rhoNorm xs.sum ≤ NeutralSquare.norm xs := by
    rw [hs, ← he]
    exact h
  have hy' : rhoNorm ys.sum ≤ NeutralSquare.norm ys := by
    rw [← he]
  have hxe := single_string_rigidity hp hx
  have hye := single_string_rigidity hpos hy'
  calc
    xs = if xs.sum = 0 then [] else [xs.sum] := hxe
    _ = if ys.sum = 0 then [] else [ys.sum] := by rw [hs]
    _ = ys := hye.symm

theorem metaplectic_rho_square (s : Signature) (hm : s.kind = .M) :
    2 * (∑ i : Fin (s.dim / 2), (family s.kind).twiceRho s.dim i.val ^ 2) = rhoNorm (s.dim + 1)
      := by
  obtain ⟨t, ht, hd, hf⟩ := even_symplectic_model s hm
  have hw := principal_rho_square t (by rw [ht]; decide)
  rw [hd, hf] at hw
  rw [ht] at hw
  have he : 2 * (s.dim / 2) = s.dim := by
    have hv := s.valid
    simp [hm, BMSZ.Analysis.RootDensity.Valid, Signature.dim] at hv ⊢
    omega
  simpa only [principalRows, string_norm_single, he] using hw

theorem dual_sum_principal {s : Signature} {xs : DualPart} (ho : DualOrbit xs (Counting.root
    s.kind)) (hd : s.dim = orbitDim xs (Counting.root s.kind)) :
    xs.sum = (principalRows (s.dim / 2) (.classical s.kind)).sum := by
  have hv := s.valid
  have hp := ho.size
  cases e : s.kind <;>
    simp [e, Signature.dim, BMSZ.Analysis.RootDensity.Valid, Counting.root,
      orbitDim, principalRows] at hv hp hd ⊢ <;>
    (try split) <;>
    (try simp only [List.sum_cons, List.sum_nil]) <;>
    omega

theorem principal_parameter_square (s : Signature) (hm : s.kind ≠ .M ∨ s.dim = 0) :
    (∑ i : Fin (s.dim / 2), ((Neutral.values (principalRows (s.dim / 2) (.classical
      s.kind))).getD i.val 0) ^ 2) = ∑ i : Fin (s.dim / 2), (family s.kind).twiceRho s.dim i.val
      ^ 2 := by
  apply Finset.sum_congr rfl
  intro i _
  have h : s.kind ≠ .M := by
    rcases hm with h | h
    · exact h
    · have hi := i.isLt
      omega
  rw [principal_shift s h i.val i.isLt]

end BMSZ.Theory.Paper.JAMS.Family
