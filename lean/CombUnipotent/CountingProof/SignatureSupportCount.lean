import CombUnipotent.CountingProof.SignatureSupportLabels
import CombUnipotent.CountingProof.Count

/-!
# Ordered real forms supporting a mixed-parity B or D input

The GL part consumes the same amount of each coordinate. Apply the
good-parity interval to what remains. This tests nonemptiness without
forming any list of coefficients or any painting.
-/

namespace BMSZ.Counting
open Analysis (Kind)
open DualPart Orbit SignatureCounts

variable {xs : DualPart} {s : Kind} {z : Signs}

def orthogonalMin (xs : DualPart) (s : Kind) : ℕ := nb xs s + signatureMin (good xs s)

private theorem special_positive (h : OrbitInput xs (root s)) (hs : s = .B ∨ s = .D)
    (hz : Form xs s z) :
    0 < specialCount xs s z ↔ signatureMin xs ≤ min z.1 z.2 := by
  have hw : ∅ ∈ selections xs (root s) := Finset.mem_powerset.mpr (Finset.empty_subset _)
  have he : 0 < specialCount xs s z ↔
      z.1+z.2 = orbitDim xs (root s) ∧ signatureMin xs ≤ min z.1 z.2 := by
    rcases hs with rfl|rfl
    · exact bd_signature_iff (b := true) h hw z
    · exact bd_signature_iff (b := false) h hw z
  rw [he, and_iff_right hz.dimension]

private theorem good_positive (h : OrbitInput xs (root s)) (hs : s = .B ∨ s = .D)
    (hz : Form xs s z) :
    0 < goodCount xs s z ↔ signatureMin xs ≤ min z.1 z.2 := by
  have hd : 0 < decorations xs s := by
    unfold decorations
    split
    · exact Nat.zero_lt_one
    · exact pow_pos (by decide) _
  rw [goodCount, Nat.mul_pos_iff_of_pos_left hd, special_positive h hs hz]

theorem count_orthogonal_positive (h : DualOrbit xs (root s)) (hs : s = .B ∨ s = .D)
    (hz : Form xs s z) (i : Branch) :
    0 < count xs s z i ↔ orthogonalMin xs s ≤ min z.1 z.2 := by
  have hp : 0 < Bad.glCount (bad xs s) s := by
    unfold Bad.glCount
    split
    · exact Finset.prod_pos fun _ _ ↦ Nat.succ_pos _
    · exact Nat.zero_lt_one
  have hn : ¬ Exceptional xs s := by
    intro he
    rcases hs with rfl|rfl <;> cases he.1
  rw [count_eq h, mixedCount, orthogonalMin]
  split
  · next hr =>
    rw [Nat.mul_pos_iff_of_pos_left hp, good_positive (xs := good xs s) h.good hs (reduced_form h hz hr.1)]
    have hf := hr.1
    unfold Fits at hf
    dsimp only [reduced, TypeA.residual]
    omega
  · next hr =>
    have hf : ¬ Fits xs s z := fun hf ↦ hr ⟨hf, fun he ↦ (hn he).elim⟩
    unfold Fits at hf
    omega

theorem coherent_orthogonal_nonempty (h : DualOrbit xs (root s)) (hs : s = .B ∨ s = .D)
    (hz : Form xs s z) (i : Branch) :
    Nonempty (Coherent h z i) ↔ orthogonalMin xs s ≤ min z.1 z.2 := by
  have hf : Finite (Coherent h z i) := by
    by_cases hr : Relevant xs s z i
    · exact Finite.of_equiv (Levi h z) (leviEquiv h hr).symm
    · rw [Coherent, ite_eq_right hr]
      infer_instance
  rw [← count_orthogonal_positive h hs hz i, count_spec h]
  rw [Nat.card_pos_iff, and_iff_left hf]

/-- Full validation and support in one statement. Both orientations give the same test. -/
theorem count?_orthogonal_positive (xs : DualPart) (hs : s = .B ∨ s = .D)
    (z : Signs) (i : Branch) :
    (∃ n, count? xs s z i = some n ∧ 0 < n) ↔
      DualOrbit xs (root s) ∧ Form xs s z ∧ orthogonalMin xs s ≤ min z.1 z.2 := by
  unfold count?
  split
  · next h => simp [h.1, h.2, count_orthogonal_positive h.1 hs h.2]
  · next h =>
    exact iff_of_false (fun ⟨_,he,_⟩ ↦ by contradiction) (fun he ↦ h ⟨he.1,he.2.1⟩)

end BMSZ.Counting
