import CombUnipotent.CountingProof.QuaternionicSupport

/-!
# Fixed real forms for mixed-parity inputs

Combine the good blocks and the general linear part. The final criterion
uses only row lengths, the real form and the orientation of a very even input.
-/

namespace BMSZ.Counting

open Analysis (Kind)
open DualPart Orbit SignatureCounts
open Quaternionic (lowerC rowProduct)

variable {xs : DualPart} {s : Kind} {z : Signs}

theorem count_Cstar_positive (h : DualOrbit xs (root .Cstar)) (hz : Form xs .Cstar z)
    (i : Branch) :
    0 < count xs .Cstar z i ↔ Quasi (good xs .Cstar) .C ∧
      nb xs .Cstar + lowerC (good xs .Cstar) ≤ min z.1 z.2 := by
  rw [count_eq h]
  by_cases hr : Relevant xs .Cstar z i
  · have hf := reduced_form h hz hr.1
    have he : bothEven (reduced xs .Cstar z) := hf.allowed rfl
    have hd : (reduced xs .Cstar z).1 + (reduced xs .Cstar z).2 =
        orbitDim (good xs .Cstar) .C := hf.dimension
    rw [quaternionic_count rfl hr]
    change 0 < Quaternionic.countC (good xs .Cstar) (reduced xs .Cstar z) ↔ _
    rw [Quaternionic.countC_positive_iff (dp := good xs .Cstar) h.good,
      and_iff_right hd, and_iff_right he]
    apply and_congr_right'
    have hb := hr.1
    dsimp only [Fits] at hb
    dsimp only [reduced, TypeA.residual]
    omega
  · have hb : ¬ Fits xs .Cstar z := fun hf ↦ hr ⟨hf,fun he ↦ by cases he.1⟩
    rw [mixedCount, ite_eq_right hr]
    unfold Fits at hb
    omega

/-- The C* generating polynomial, including the translation by the general linear part. -/
theorem count_Cstar_product {R : Type*} [CommSemiring R] (h : DualOrbit xs (root .Cstar))
    (i : Branch) (x y : R) :
    let g := good xs .Cstar
    let t := Quaternionic.heights g
    (∑ k : Fin xs.sum,
      count xs .Cstar (k.val,xs.sum-1-k.val) i • (x ^ k.val * y ^ (xs.sum-1-k.val))) =
      (x*y)^nb xs .Cstar * ∏ j, if t.a j ≤ t.b j then
        (x*y)^(2*t.a j) * Quaternionic.nu (t.b j - t.a j) x y else 0 := by
  intro g t
  let m := nb xs .Cstar
  have hg : OrbitInput g .C := h.good
  have hp : 0 < g.sum := by
    suffices ∀ l : DualPart, OrbitInput l .C → 0 < l.sum from this g hg
    rintro (_|⟨a,l⟩) hl
    · have := hl.length_C rfl; contradiction
    · rw [List.sum_cons]
      exact Nat.add_pos_left hl.head_pos _
  have hd : xs.sum-1 = g.sum-1+2*m := h.dimension_split
  have hx : xs.sum % 2 = 1 := h.size
  have hbound (j : Fin g.sum) : m+j.val < xs.sum := by
    have hj : j.val < g.sum := j.isLt
    omega
  let f (j : Fin g.sum) : Fin xs.sum := ⟨m+j.val,hbound j⟩
  have hi : Function.Injective f := by
    intro j k h
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
  let F (k : Fin xs.sum) :=
    count xs .Cstar (k.val,xs.sum-1-k.val) i • (x ^ k.val * y ^ (xs.sum-1-k.val))
  have hs : (∑ k ∈ Finset.univ.image f, F k) = ∑ k, F k := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ hk
    have hr : ¬ Relevant xs .Cstar (k.val,xs.sum-1-k.val) i := by
      rintro ⟨⟨ha,hb⟩,_⟩
      change m ≤ k.val at ha
      change m ≤ xs.sum-1-k.val at hb
      apply hk
      refine Finset.mem_image.mpr ⟨⟨k.val-m,by omega⟩,Finset.mem_univ _,?_⟩
      exact Fin.ext (Nat.add_sub_of_le ha)
    unfold F
    rw [count_eq h, mixedCount, ite_eq_right hr, zero_smul]
  change (∑ k, F k) = (x*y)^m * _
  unfold t
  rw [← hs, Finset.sum_image hi.injOn, ← Quaternionic.countC_product hg, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have he : xs.sum-1-(m+j.val) = m + (g.sum-1-j.val) := by omega
  have hr : Relevant xs .Cstar (m+j.val,m+(g.sum-1-j.val)) i :=
    ⟨⟨Nat.le_add_right _ _,Nat.le_add_right _ _⟩,fun he ↦ by cases he.1⟩
  have hz : reduced xs .Cstar (m+j.val,m+(g.sum-1-j.val)) = (j.val,g.sum-1-j.val) := by
    simp [reduced, TypeA.residual, m]
  dsimp only [F, f]
  rw [he, count_eq h, quaternionic_count rfl hr, hz]
  simp only [specialCount, nsmul_eq_mul, mul_pow, pow_add, g, mul_assoc, mul_left_comm, mul_comm]

/-- On a valid D* form the orientation is the only possible extra obstruction. -/
theorem count_Dstar_product (h : DualOrbit xs (root .Dstar)) (hz : Form xs .Dstar z)
    (i : Branch) :
    count xs .Dstar z i = if Exceptional xs .Dstar → i = .I then
      rowProduct (good xs .Dstar).tail else 0 := by
  have hb := fits_balanced h hz rfl
  rw [count_eq h]
  split
  · next hi =>
    have hf := reduced_form h hz hb
    have hs : (reduced xs .Dstar z).1 = (reduced xs .Dstar z).2 := hf.allowed
    have hd : (reduced xs .Dstar z).1 + (reduced xs .Dstar z).2 =
        (good xs .Dstar).sum := hf.dimension
    have he : reduced xs .Dstar z = ((good xs .Dstar).sum/2,(good xs .Dstar).sum/2) :=
      Prod.ext (by omega) (by omega)
    rw [quaternionic_count (s := .Dstar) rfl ⟨hb,hi⟩]
    exact (Quaternionic.countD_product (dp := good xs .Dstar) h.good _).trans (ite_eq_left he)
  · next hi => exact ite_eq_right (show ¬ Relevant xs .Dstar z i from fun hr ↦ hi hr.2)

theorem count_Dstar_positive (h : DualOrbit xs (root .Dstar)) (hz : Form xs .Dstar z)
    (i : Branch) :
    0 < count xs .Dstar z i ↔ Quasi (good xs .Dstar) .D ∧ (Exceptional xs .Dstar → i = .I) := by
  have hg : OrbitInput (good xs .Dstar) .D := h.good
  have hp : 0 < rowProduct (good xs .Dstar).tail ↔ Quasi (good xs .Dstar) .D := by
    rw [← Quaternionic.card_ExtD hg, Nat.card_pos_iff,
      and_iff_left (inferInstance : Finite (Quaternionic.ExtD (good xs .Dstar)))]
    exact (Quaternionic.nonempty_D hg).1
  rw [count_Dstar_product h hz i]
  split <;> simp_all

private theorem cm_special_pos {b : Bool} (h : OrbitInput xs (cmLabel b))
    (hd : z.1 + z.2 = orbitDim xs (cmLabel b)) (he : z.1 = z.2) :
    0 < coeff (signatureTerms xs (cmLabel b) ∅) z := by
  have hw : ∅ ∈ selections xs (cmLabel b) := Finset.mem_powerset.mpr (Finset.empty_subset _)
  cases xs with
  | nil =>
    rw [cmCount_eq h hw, cmCount]
    dsimp only
    rw [ite_eq_left (show (orbitDim [] (cmLabel b) / 2, orbitDim [] (cmLabel b) / 2) = z from
      Prod.ext (by omega) (by omega))]
    cases b
    · have := h.length_C rfl; contradiction
    · exact Nat.zero_lt_one
  | cons x l =>
    rw [signatureTerms_coeff]
    apply (cm_signature_positive_iff h hw z).mpr
    rw [specialSize_eq h]
    exact Prod.ext (by omega) (by omega)

theorem count_balanced_positive (h : DualOrbit xs (root s)) (hz : Form xs s z)
    (hs : s = .C ∨ s = .M) (i : Branch) :
    0 < count xs s z i := by
  have hf := reduced_form h hz (fits_balanced h hz (by rcases hs with rfl|rfl <;> rfl))
  rw [count_eq h, balanced_count h hz hs, goodCount]
  refine Nat.mul_pos (Finset.prod_pos fun _ _ ↦ Nat.succ_pos _)
    (Nat.mul_pos ?_ ?_)
  · unfold decorations
    split
    · exact Nat.zero_lt_one
    · exact pow_pos (by decide) _
  · rcases hs with rfl|rfl
    · exact cm_special_pos (xs := good xs .C) (b := false) h.good hf.dimension hf.allowed
    · exact cm_special_pos (xs := good xs .M) (b := true) h.good hf.dimension hf.allowed

/-- Extra conditions after validating the dual partition and the ordered signature. -/
def Supported (xs : DualPart) (s : Kind) (z : Signs) (i : Branch) : Prop :=
  match s with
  | .B | .D => orthogonalMin xs s ≤ min z.1 z.2
  | .C | .M => True
  | .Cstar => Quasi (good xs s) .C ∧ nb xs s + lowerC (good xs s) ≤ min z.1 z.2
  | .Dstar => Quasi (good xs s) .D ∧ (Exceptional xs s → i = .I)

theorem count_positive_iff (h : DualOrbit xs (root s)) (hz : Form xs s z) (i : Branch) :
    0 < count xs s z i ↔ Supported xs s z i := by
  cases s with
  | B => exact count_orthogonal_positive h (.inl rfl) hz i
  | D => exact count_orthogonal_positive h (.inr rfl) hz i
  | C => exact iff_of_true (count_balanced_positive h hz (.inl rfl) i) trivial
  | M => exact iff_of_true (count_balanced_positive h hz (.inr rfl) i) trivial
  | Cstar => exact count_Cstar_positive h hz i
  | Dstar => exact count_Dstar_positive h hz i

theorem coherent_nonempty_iff (h : DualOrbit xs (root s)) (hz : Form xs s z) (i : Branch) :
    Nonempty (Coherent h z i) ↔ Supported xs s z i := by
  have hf : Finite (Coherent h z i) := by
    by_cases hr : Relevant xs s z i
    · exact Finite.of_equiv (Levi h z) (leviEquiv h hr).symm
    · rw [Coherent, ite_eq_right hr]
      infer_instance
  rw [← count_positive_iff h hz i, count_spec h, Nat.card_pos_iff, and_iff_left hf]

theorem count?_positive_iff (xs : DualPart) (s : Kind) (z : Signs) (i : Branch) :
    (∃ n, count? xs s z i = some n ∧ 0 < n) ↔
      DualOrbit xs (root s) ∧ Form xs s z ∧ Supported xs s z i := by
  unfold count?
  split
  · next h => simp [h.1, h.2, count_positive_iff h.1 h.2]
  · next h =>
    exact iff_of_false (fun ⟨_,he,_⟩ ↦ by contradiction) (fun he ↦ h ⟨he.1,he.2.1⟩)

end BMSZ.Counting
