import CombUnipotent.CountingProof.PrintedRecurrence
import CombUnipotent.Orbit.Dimension

/-!
# Exact scope of the printed shifts in Counting Proposition 10.11

All three tail classes occur once the input has two positive rows.
Consequently each of their homogeneous polynomials detects the shift,
as does the sum. A wrong shift misses every signature of the given dimension.
-/

namespace SignatureCounts

/-- Keep one tail class, or take the sum over all classes. -/
def Triple.seriesAt (f : Triple) : Option TailClass → Terms
  | none => f.all
  | some c => f.get c

private theorem product_offset (z : ℕ) (l r : Terms) :
    product z l r = shift (z,z) (product 0 l r) := by
  simp only [product, shift, List.map_flatMap, List.map_map, Function.comp_def,
    zero_add, Nat.add_assoc]

private theorem step_offset (k z : ℕ) (strict : Bool) (f : Triple) (c : TailClass) :
    (step k z strict f).get c = shift (z,z) ((step k 0 strict f).get c) := by
  rw [step_get, step_get]
  split
  · exact product_offset _ _ _
  · rw [product_offset z, product_offset z]
    exact (List.map_append ..).symm

theorem seriesAt_shift (k z : ℕ) (strict : Bool) (f : Triple) (s : Option TailClass) :
    (step k z strict f).seriesAt s = shift (z,z) ((step k 0 strict f).seriesAt s) := by
  cases s with
  | some c => exact step_offset k z strict f c
  | none =>
    have hd := step_offset k z strict f .DD
    have hr := step_offset k z strict f .RC
    have hs := step_offset k z strict f .SS
    simp only [Triple.get, shift] at hd hr hs
    simp only [Triple.seriesAt, Triple.all, hd, hr, hs, shift, List.map_append]

private theorem tail_positive (k : ℕ) (hk : 0 < k) (c : TailClass) :
    0 < ((tailD k).get c).length := by
  cases c <;> simp [tailD, Triple.get, shift, nuTerms] <;> omega

private theorem single_positive (k : ℕ) (hk : 0 < k) (c : TailClass) :
    0 < ((singleB k).get c).length := by
  cases c <;> simp [singleB, Triple.get, shift, nuTerms]
  omega

end SignatureCounts

namespace DualPart
open SignatureCounts

variable {dp : DualPart} {x y : ℕ} {b : Bool} {w : PPSet} {u : Exponent}

/-- All three classes occur on a nonempty admissible input. For an empty
inner input only the strict branch of the numerical recursion is used. -/
theorem recurse_tail_positive {dp : DualPart} (h : OrbitInput dp (bdLabel b))
    (hn : dp ≠ []) (c : TailClass) :
    0 < ((recurse b dp).get c).length := by
  match dp with
  | [] => contradiction
  | [x] =>
    have hp := h.head_pos
    cases b
    · exact tail_positive (x/2+1) (Nat.succ_pos _) c
    · have he : x % 2 = 0 := h.head_mod
      exact single_positive (x/2) (by omega) c
  | x :: y :: l =>
    have ht := tail_positive ((x-y)/2+1) (Nat.succ_pos _) c
    rw [recurse_pair, step_get]
    by_cases hl : l = []
    · subst l
      rw [show BMSZ.Orbit.first [] = 0 by rfl, ite_eq_left (decide_eq_true h.tail.head_pos),
        length_product]
      exact Nat.mul_pos ht (by cases b <;> decide)
    · have hd : 0 < (recurse b l).d.length := recurse_tail_positive (bd_rest h) hl .DD
      split
      · rw [length_product]
        exact Nat.mul_pos ht (by simp only [Triple.all, List.length_append]; omega)
      · rw [List.length_append, length_product]
        exact lt_of_lt_of_le (Nat.mul_pos ht hd) (Nat.le_add_right _ _)

theorem byTail_positive (h : OrbitInput dp (bdLabel b)) (hw : w ∈ selections dp (bdLabel b))
    (hn : dp ≠ []) (s : Option TailClass) : 0 < ((byTail dp b w).seriesAt s).length := by
  have hp (c : TailClass) : 0 < ((byTail dp b w).get c).length := by
    rw [(prop_10_11_all h hw c).length_eq]
    exact recurse_tail_positive h hn c
  cases s with
  | some c => exact hp c
  | none =>
    have hd : 0 < (byTail dp b w).d.length := hp .DD
    simp only [Triple.seriesAt, Triple.all, List.length_append]
    omega

/-- Homogeneity of each tail class on the original selected shapes. -/
theorem byTail_degree (h : OrbitInput dp (bdLabel b)) (hw : w ∈ selections dp (bdLabel b))
    {s : Option TailClass} (hu : u ∈ (byTail dp b w).seriesAt s) :
    u.1 + u.2 = orbitDim dp (bdLabel b) := by
  have ha : u ∈ (byTail dp b w).all := by
    cases s with
    | none => exact hu
    | some c =>
      cases c <;> simp only [Triple.all, List.mem_append, Triple.seriesAt, Triple.get] at hu ⊢
      · exact .inl (.inl hu)
      · exact .inl (.inr hu)
      · exact .inr hu
  rw [byTail_eq] at ha
  obtain ⟨τ,ht,rfl⟩ := List.mem_map.mp ((all_terms _).mem_iff.mpr ha)
  obtain ⟨he,hm⟩ := mem_bdList.mp ht
  have ho := h.of_ordinary he.symm
  rcases bd_cases he with ⟨rfl,hb⟩|⟨rfl,hd⟩
  · rcases hb with ha|ha <;> rw [ha] at ho hm <;> exact selected_signature ho hw hm
  · rw [hd] at ho hm
    exact selected_signature ho hw hm

/-- The candidate right side of Proposition 10.11 at a proposed exponent z.
The pair test uses the primitive set. The inner polynomial is the actual
one on the twice-descended selection. -/
def proposedSeries (x y : ℕ) (dp : DualPart) (b : Bool) (w : PPSet)
    (z : ℕ) (s : Option TailClass) : Terms :=
  (step ((x-y)/2+1) z (decide (0 ∈ primitivePairs (x :: y :: dp) (bdLabel b)))
    (byTail dp b w.descendCM)).seriesAt s

theorem proposed_correct (h : OrbitInput (x :: y :: dp) (bdLabel b))
    (hw : w ∈ selections (x :: y :: dp) (bdLabel b)) (s : Option TailClass) :
    ((byTail (x :: y :: dp) b w).seriesAt s).Perm (proposedSeries x y dp b w (y-1) s) := by
  have he := prop_10_11_primitive h hw
  cases s with
  | some c => exact he c
  | none => exact ((he .DD).append (he .RC)).append (he .SS)

theorem proposed_shift (x y : ℕ) (dp : DualPart) (b : Bool) (w : PPSet)
    (z : ℕ) (s : Option TailClass) :
    proposedSeries x y dp b w z s = shift (z,z) (proposedSeries x y dp b w 0 s) :=
  seriesAt_shift _ _ _ _ _

/-- The total count in each class is unchanged for every proposed shift. -/
theorem proposed_mass (h : OrbitInput (x :: y :: dp) (bdLabel b))
    (hw : w ∈ selections (x :: y :: dp) (bdLabel b)) (z : ℕ) (s : Option TailClass) :
    (proposedSeries x y dp b w z s).length = ((byTail (x :: y :: dp) b w).seriesAt s).length := by
  rw [(proposed_correct h hw s).length_eq, proposed_shift _ _ _ _ _ z,
    proposed_shift _ _ _ _ _ (y-1), shift, shift, List.length_map, List.length_map]

/-- Degree of every term, written additively so that a shift below the
correct value is included without truncated subtraction of degrees. -/
theorem proposed_degree (h : OrbitInput (x :: y :: dp) (bdLabel b))
    (hw : w ∈ selections (x :: y :: dp) (bdLabel b)) {z : ℕ} {s : Option TailClass}
    (hu : u ∈ proposedSeries x y dp b w z s) :
    u.1 + u.2 + 2*(y-1) = orbitDim (x :: y :: dp) (bdLabel b) + 2*z := by
  rw [proposed_shift, shift] at hu
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
  have he : (y-1+v.1,y-1+v.2) ∈ (byTail (x :: y :: dp) b w).seriesAt s := by
    rw [(proposed_correct h hw s).mem_iff, proposed_shift, shift]
    exact List.mem_map.mpr ⟨v,hv,rfl⟩
  have hd := byTail_degree h hw he
  dsimp only at hd ⊢
  omega

/-- At any actual dimension a wrong exponent makes all coefficients zero. -/
theorem proposed_coefficient (h : OrbitInput (x :: y :: dp) (bdLabel b))
    (hw : w ∈ selections (x :: y :: dp) (bdLabel b)) (z : ℕ) (s : Option TailClass)
    (hu : u.1 + u.2 = orbitDim (x :: y :: dp) (bdLabel b)) :
    coeff (proposedSeries x y dp b w z s) u =
      if z = y-1 then coeff ((byTail (x :: y :: dp) b w).seriesAt s) u else 0 := by
  split
  · subst z
    exact (proposed_correct h hw s).symm.count_eq u
  · apply List.count_eq_zero.mpr
    intro hm
    have := proposed_degree h hw hm
    omega

/-- Every wrong exponent loses a positive coefficient, even if the comparison
is restricted to one tail class and to signatures of the given real dimension. -/
theorem proposed_failure (h : OrbitInput (x :: y :: dp) (bdLabel b))
    (hw : w ∈ selections (x :: y :: dp) (bdLabel b)) {z : ℕ} (hz : z ≠ y-1)
    (s : Option TailClass) :
    ∃ u : Exponent, u.1 + u.2 = orbitDim (x :: y :: dp) (bdLabel b) ∧
      0 < coeff ((byTail (x :: y :: dp) b w).seriesAt s) u ∧
      coeff (proposedSeries x y dp b w z s) u = 0 := by
  have hp := byTail_positive h hw (by simp) s
  obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp hp)
  have hd := byTail_degree h hw hu
  exact ⟨u,hd,List.count_pos_iff.mpr hu,(proposed_coefficient h hw z s hd).trans (ite_eq_right hz)⟩

/-- Agreement at every legal ordered signature uniquely determines z. -/
theorem shift_iff_dimension (h : OrbitInput (x :: y :: dp) (bdLabel b))
    (hw : w ∈ selections (x :: y :: dp) (bdLabel b)) (z : ℕ) (s : Option TailClass) :
    (∀ u : Exponent, u.1 + u.2 = orbitDim (x :: y :: dp) (bdLabel b) →
      coeff (proposedSeries x y dp b w z s) u =
      coeff ((byTail (x :: y :: dp) b w).seriesAt s) u) ↔ z = y-1 := by
  constructor
  · intro he
    by_contra hz
    obtain ⟨u,hd,hp,h0⟩ := proposed_failure h hw hz s
    exact hp.ne' ((he u hd).symm.trans h0)
  · rintro rfl u _
    exact (proposed_correct h hw s).symm.count_eq u

/-- The same criterion for equality of all polynomial coefficients. -/
theorem shift_iff (h : OrbitInput (x :: y :: dp) (bdLabel b))
    (hw : w ∈ selections (x :: y :: dp) (bdLabel b)) (z : ℕ) (s : Option TailClass) :
    (∀ u, coeff (proposedSeries x y dp b w z s) u =
      coeff ((byTail (x :: y :: dp) b w).seriesAt s) u) ↔ z = y-1 := by
  refine ⟨fun e ↦ (shift_iff_dimension h hw z s).mp fun u _ ↦ e u, ?_⟩
  rintro rfl u
  exact (proposed_correct h hw s).symm.count_eq u

end DualPart

namespace DualPart
open SignatureCounts

variable {dp : DualPart} {x y : ℕ} {b : Bool} {w : PPSet} {u : Exponent}

/-- The actual paintings at a fixed ordered signature, retaining both labels in B. -/
noncomputable def orderedPaintings (dp : DualPart) (b : Bool) (w : PPSet) (s : Option TailClass)
    (u : Exponent) : Finset PBP := by
  classical
  exact (bdList dp b w).toFinset.filter fun τ ↦
    (s = none ∨ s = some (tailClass τ)) ∧ τ.signature = u

theorem byTail_card (dp : DualPart) (b : Bool) (w : PPSet) (s : Option TailClass) (u : Exponent) :
    coeff ((byTail dp b w).seriesAt s) u = (orderedPaintings dp b w s u).card := by
  classical
  rw [byTail_eq, orderedPaintings]
  cases s with
  | none =>
    rw [Triple.seriesAt, coeff_classify, coeff, List.count_eq_countP, List.countP_map,
      List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((nodup_bdList _ _ _).filter _)]
    apply congrArg Finset.card
    ext τ
    simp
  | some c =>
    rw [Triple.seriesAt, classify_get, coeff, List.count_eq_countP, List.countP_map,
      List.countP_filter, List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup ((nodup_bdList _ _ _).filter _)]
    apply congrArg Finset.card
    ext τ
    simp
    exact fun _ ↦ and_comm.trans (and_congr_left' eq_comm)

/-- The first column of the dual diagram as given by the input rows. -/
def dualFirstColumn (dp : DualPart) : ℕ :=
  (YoungDiagram.ofRowLens (regular dp) (regular_sorted dp)).colLen 0

theorem dualFirstColumn_eq {γ : RootType} (h : OrbitInput dp γ) :
    dualFirstColumn dp = dp.length := by
  rw [dualFirstColumn, ← YoungDiagram.length_rowLens,
    YoungDiagram.rowLens_length_ofRowLens (regular_pos dp), h.regular]

/-- The two exponents printed in Counting v4, pp. 72–73, Proposition 10.11. -/
def printedExponent (dp : DualPart) (b : Bool) : ℕ :=
  if 0 ∈ primitivePairs dp (bdLabel b) then dualFirstColumn dp else dualFirstColumn dp - 1

theorem printedExponent_eq_iff (h : OrbitInput (x :: y :: dp) (bdLabel b)) :
    printedExponent (x :: y :: dp) b = y-1 ↔
      y = (x :: y :: dp).length + (if 0 ∈ primitivePairs (x :: y :: dp) (bdLabel b)
        then 1 else 0) := by
  have hy := h.tail.head_pos
  rw [printedExponent, dualFirstColumn_eq h]
  simp only [List.length_cons]
  split <;> omega

/-- Exact range of validity of the printed formula for each class, and for their sum. -/
theorem printed_recurrence_iff (h : OrbitInput (x :: y :: dp) (bdLabel b))
    (hw : w ∈ selections (x :: y :: dp) (bdLabel b)) (s : Option TailClass) :
    (∀ u, coeff (proposedSeries x y dp b w (printedExponent (x :: y :: dp) b) s) u =
      (orderedPaintings (x :: y :: dp) b w s u).card) ↔
      y = (x :: y :: dp).length + (if 0 ∈ primitivePairs (x :: y :: dp) (bdLabel b)
        then 1 else 0) := by
  simp only [← byTail_card, shift_iff h hw, printedExponent_eq_iff h]

/-- A single signature can mask the discrepancy precisely when its actual count vanishes. -/
theorem printed_signature_iff (h : OrbitInput (x :: y :: dp) (bdLabel b))
    (hw : w ∈ selections (x :: y :: dp) (bdLabel b)) (s : Option TailClass)
    (hu : u.1 + u.2 = orbitDim (x :: y :: dp) (bdLabel b)) :
    coeff (proposedSeries x y dp b w (printedExponent (x :: y :: dp) b) s) u =
      (orderedPaintings (x :: y :: dp) b w s u).card ↔
      y = (x :: y :: dp).length + (if 0 ∈ primitivePairs (x :: y :: dp) (bdLabel b)
        then 1 else 0) ∨ orderedPaintings (x :: y :: dp) b w s u = ∅ := by
  rw [proposed_coefficient h hw _ s hu, byTail_card, ← printedExponent_eq_iff h]
  split
  · next he => simp [he]
  · next he => simp [he, eq_comm]

/-- In type D the first column has even height and the second row has odd length.
Thus the nonprimitive branch can never have the right shift. -/
theorem printed_recurrence_D_iff (h : OrbitInput (x :: y :: dp) (bdLabel false))
    (hw : w ∈ selections (x :: y :: dp) (bdLabel false)) (s : Option TailClass) :
    (∀ u, coeff (proposedSeries x y dp false w (printedExponent (x :: y :: dp) false) s) u =
      (orderedPaintings (x :: y :: dp) false w s u).card) ↔
      0 ∈ primitivePairs (x :: y :: dp) .D ∧ y = (x :: y :: dp).length + 1 := by
  have hy : y % 2 = 1 := h.tail.head_mod
  have hn := h.length_D rfl
  rw [printed_recurrence_iff h hw, show bdLabel false = RootType.D by rfl]
  split
  · next hp => simp [hp]
  · next hp => rw [iff_false_intro hp, false_and, iff_false]; omega

end DualPart
