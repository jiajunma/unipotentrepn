import CombUnipotent.Theory.JAMSAxisEntries

/-! # The full doubled eigenvalues and their trace -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Analysis BMSZ.Analysis.RootDensity BMSZ.Analysis.SectionTen.InductionStep
open BMSZ.Orbit DualPart
open Module

theorem neutral_full_trace {f : Family} {n : ℕ} (hc : classicalSize f n) (l : List ℤ) (H :
    matrixDiagonal f n) :
    Matrix.trace ((neutralAxis f n l).val.val * H.val.val) = 4 * neutralFunctional f n l H := by
  rw [neutral_axis_trace l H]
  simp only [axis_entry_cast, sub_mul, Finset.sum_sub_distrib]
  rw [reflected_coordinate_sum hc (leadingPart (fun j ↦ (l.getD j.val 0 : ℂ))) H]
  rw [leading_functional_sum l H]
  ring

theorem metaplectic_axis_spectrum {s : Signature} {xs : DualPart} (ho : DualOrbit xs (Counting.root
    s.kind)) (hd : s.dim = orbitDim xs (Counting.root s.kind)) (hm : s.kind = .M) :
    (List.ofFn (axisEntry s.dim (Neutral.values xs))).Perm (xs.flatMap Neutral.spectrum) := by
  have hs := classical_neutral_size ho hd
  rw [hm] at hs
  change s.dim = xs.sum ∧ s.dim % 2 = 0 at hs
  obtain ⟨hs1, hs2⟩ := hs
  have hlen := classical_parameter_length ho hd
  have hsize : s.dim = 2 * (Neutral.values xs).length := by
    omega
  rw [axis_entries_even (Neutral.values xs) hsize]
  have hz : xs.sum % 2 = 0 := by
    omega
  have hhalf := (Neutral.half_neutral xs).symm
  rw [hz] at hhalf
  simp only [List.replicate_zero, List.append_nil] at hhalf
  exact ((List.reverse_perm _).append_left _).trans
    ((axis_pair_perm (Neutral.parameter xs)).trans hhalf)

theorem metaplectic_axis_size {s : Signature} {xs : DualPart} (ho : DualOrbit xs (Counting.root
    s.kind)) (hd : s.dim = orbitDim xs (Counting.root s.kind)) (hm : s.kind = .M) :
    s.dim = xs.sum ∧ Even s.dim ∧ family s.kind = Family.symplectic := by
  have h := classical_neutral_size ho hd
  rw [hm] at h
  change s.dim = xs.sum ∧ s.dim % 2 = 0 at h
  refine ⟨h.1, Nat.even_iff.mpr h.2, ?_⟩
  rw [hm]
  rfl

end BMSZ.Theory.Paper.JAMS.Family
