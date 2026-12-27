import CombUnipotent.CountingProof.SelectedSymbol
import CombUnipotent.CountingProof.ShiftRigidity

/-!
# Counting Proposition 10.12 by primitive pair, class and ordered signature

Refine the count by the signature and class of the actual descended painting.
A missing second row in C changes the primitive test, but the smaller diagram
has no s term. The proposed shifts in Proposition 10.11 all give the right
specialization at (1,1). Only the corrected shift gives the same result
by summing coefficients of the prescribed dimension.
-/

namespace SignatureCounts

/-- Sum the two mandatory classes and optionally the s class. -/
def classSum (strict : Bool) (f : TailClass → ℕ) : ℕ :=
  f .DD + f .RC + (if strict then f .SS else 0)

theorem readCM_classSum (strict : Bool) (f : Triple) :
    readCM strict f = classSum strict (fun c ↦ (f.get c).length) := by
  cases strict <;> simp [readCM, evaluate_one, classSum, Triple.all, Triple.get, add_assoc]

/-- Sum just the coefficients of the indicated dimension, including both endpoints. -/
def degreeSum (n : ℕ) (l : Terms) : ℕ :=
  ∑ i ∈ Finset.range (n+1), coeff l (i,n-i)

theorem degreeSum_eq {n : ℕ} {l : Terms} (hd : ∀ u ∈ l, u.1 + u.2 = n) :
    degreeSum n l = l.length := by
  let f := fun i : ℕ ↦ (i,n-i)
  have hi : Function.Injective f := fun i j h ↦ (Prod.mk.inj h).1
  have hs : l.toFinset ⊆ (Finset.range (n+1)).image f := by
    intro u hu
    have he := hd u (List.mem_toFinset.mp hu)
    exact Finset.mem_image.mpr ⟨u.1, Finset.mem_range.mpr (by omega), Prod.ext rfl (by
      dsimp only [f]
      omega)⟩
  rw [← sum_coeff, degreeSum, Finset.sum_subset hs]
  · rw [Finset.sum_image hi.injOn]
  · exact fun u _ hu ↦ List.count_eq_zero.mpr (fun h ↦ hu (List.mem_toFinset.mpr h))

end SignatureCounts

namespace DualPart
open SignatureCounts BMSZ.Orbit

variable {dp : DualPart} {b : Bool} {w : PPSet} {x y z : ℕ}

/-- Primitive membership uses the even positive gap of Definition 2.21,
with zero padding allowed in the metaplectic case. -/
theorem cm_primitive_iff (h : OrbitInput (x :: dp) (cmLabel b)) :
    0 ∈ primitivePairs (x :: dp) (cmLabel b) ↔ first dp < x ∧ (b = true ∨ dp ≠ []) := by
  rw [mem_primitivePairs_of_goodParity h.parity]
  have hr := h.regular
  cases dp with
  | nil => cases b <;> simp [cmLabel, RootType.pairStart, row, hr, oddRows, first]
  | cons y ys =>
    have hy := h.tail.head_pos
    cases b <;> simp [cmLabel, RootType.pairStart, row, hr, oddRows, hy]

/-- The s class on the smaller orthogonal diagram vanishes precisely for empty D. -/
theorem byTail_s_empty_iff (h : OrbitInput dp (bdLabel b)) (hw : w ∈ selections dp (bdLabel b)) :
    (byTail dp b w).s = [] ↔ b = false ∧ dp = [] := by
  by_cases hn : dp = []
  · subst dp
    have he : (byTail [] b w).s.length = (recurse b []).s.length :=
      (prop_10_11_all h hw .SS).length_eq
    rw [← List.length_eq_zero_iff, he]
    cases b <;> decide
  · have hp : 0 < (byTail dp b w).s.length := byTail_positive h hw hn (some .SS)
    simp [hn, List.length_pos_iff.mp hp]

/-- Proposition 10.12 as printed, before decomposing the full polynomial. -/
theorem prop_10_12_expanded (h : OrbitInput (x :: dp) (cmLabel b))
    (hw : w ∈ selections (x :: dp) (cmLabel b)) :
    let f := byTail dp b w.descendCM
    Fintype.card (Paintings (x :: dp) (cmLabel b) w) =
      if 0 ∈ primitivePairs (x :: dp) (cmLabel b) then evaluate f.all 1 1
      else evaluate f.cr 1 1 + evaluate f.d 1 1 := by
  rw [prop_10_12_all h hw, readCM]
  simp only [decide_eq_true_eq]
  split
  · rfl
  · rw [evaluate_append, add_comm]

/-- A choice between retaining or omitting s gives the true count precisely
when it uses the printed test or the input is a single C row. -/
theorem prop_10_12_branch_iff (h : OrbitInput (x :: dp) (cmLabel b))
    (hw : w ∈ selections (x :: dp) (cmLabel b)) (keep : Bool) :
    readCM keep (byTail dp b w.descendCM) = Fintype.card (Paintings (x :: dp) (cmLabel b) w) ↔
      keep = decide (0 ∈ primitivePairs (x :: dp) (cmLabel b)) ∨ b = false ∧ dp = [] := by
  rw [prop_10_12_all h hw, ← byTail_s_empty_iff (cm_orbit_tail h) (cm_selection h hw)]
  generalize byTail dp b w.descendCM = f
  generalize decide (0 ∈ primitivePairs (x :: dp) (cmLabel b)) = a
  cases keep <;> cases a <;> simp [readCM, evaluate_one, Triple.all]

theorem prop_10_12_strict (h : OrbitInput (x :: dp) (cmLabel b))
    (hw : w ∈ selections (x :: dp) (cmLabel b)) :
    readCM (decide (first dp < x)) (byTail dp b w.descendCM) =
      Fintype.card (Paintings (x :: dp) (cmLabel b) w) := by
  rw [prop_10_12_branch_iff h hw]
  simp only [cm_primitive_iff h]
  by_cases ht : b = false ∧ dp = []
  · exact .inr ht
  · have hn : b = true ∨ dp ≠ [] := by cases b <;> simp_all
    simp [hn]

theorem prop_10_12_positive (h : OrbitInput (x :: dp) (cmLabel b))
    (hw : w ∈ selections (x :: dp) (cmLabel b)) :
    0 < Fintype.card (Paintings (x :: dp) (cmLabel b) w) := by
  rw [prop_10_12_all h hw, readCM_classSum, classSum]
  have ht := cm_orbit_tail h
  have hv := cm_selection h hw
  by_cases hn : dp = []
  · subst dp
    simp only [(prop_10_11_all ht hv _).length_eq]
    cases b <;> simp [Triple.get, recurse, singleB, shift, nuTerms]
  · have hp : 0 < ((byTail dp b w.descendCM).get .DD).length :=
      byTail_positive ht hv hn (some .DD)
    omega

/-- The count at a fixed signature is positive exactly on the prescribed diagonal. -/
theorem cm_signature_positive_iff (h : OrbitInput (x :: dp) (cmLabel b))
    (hw : w ∈ selections (x :: dp) (cmLabel b)) (u : Exponent) :
    0 < cardAtSignature (x :: dp) (cmLabel b) w u ↔
      u = (specialSize (x :: dp) (cmLabel b), specialSize (x :: dp) (cmLabel b)) := by
  have hg : cmLabel b = .C ∨ cmLabel b = .M := by cases b <;> decide
  rw [cardAtSignature_CM hg h.parity hw]
  split
  · next he => simp [he, prop_10_12_positive h hw]
  · next he => simp [Ne.symm he]

end DualPart

namespace DualPart.Counting
open SignatureCounts BMSZ.Orbit

variable {dp : DualPart} {b : Bool} {w : PPSet} {x : ℕ} {ρ : PBP}

/-- The actual image from Proposition 10.8 can be tested with the primitive
pair condition of Proposition 10.12, even on the final unpaired odd row. -/
theorem cmDescend_primitive (h : OrbitInput (x :: dp) (cmLabel b))
    (hw : w ∈ selections (x :: dp) (cmLabel b)) :
    (∃ t, cmDescend h.parity hw t = ρ) ↔ ρ ∈ bdList dp b w.descendCM ∧
      (0 ∈ primitivePairs (x :: dp) (cmLabel b) ∨ tailClass ρ ≠ .SS) := by
  rw [cmDescend_image h hw, mem_cmTargets, cm_primitive_iff h]
  apply and_congr_right_iff.mpr
  intro hm
  have hle : first dp ≤ x := by
    cases dp
    · exact Nat.zero_le _
    · exact h.head_ge
  by_cases hs : tailClass ρ = .SS
  · have hn : b = true ∨ dp ≠ [] := by
      by_contra! hc
      have he := (byTail_s_empty_iff (cm_orbit_tail h) (cm_selection h hw)).mpr
        ⟨by simpa using hc.1, hc.2⟩
      have hu : ρ.signature ∈ (byTail dp b w.descendCM).s := by
        change ρ.signature ∈ (byTail dp b w.descendCM).get .SS
        rw [byTail_eq, ← part_terms]
        exact List.mem_map.mpr ⟨ρ, mem_part.mpr ⟨hm,hs⟩, rfl⟩
      simp [he] at hu
    simp [hs, hn]
    omega
  · simp [hs]

/-- Paintings of the source grouped by class and signature after descent. -/
noncomputable def cmFibre (h : OrbitInput (x :: dp) (cmLabel b))
    (hw : w ∈ selections (x :: dp) (cmLabel b)) (c : TailClass) (u : Exponent) :
    Finset (Paintings (x :: dp) (cmLabel b) w) :=
  Finset.univ.filter fun t ↦ tailClass (cmDescend h.parity hw t) = c ∧
    (cmDescend h.parity hw t).signature = u

theorem cmFibre_card (h : OrbitInput (x :: dp) (cmLabel b))
    (hw : w ∈ selections (x :: dp) (cmLabel b)) (c : TailClass) (u : Exponent) :
    (cmFibre h hw c u).card =
      if 0 ∈ primitivePairs (x :: dp) (cmLabel b) ∨ c ≠ .SS then
        (orderedPaintings dp b w.descendCM (some c) u).card
      else 0 := by
  classical
  have he : (cmFibre h hw c u).image (cmDescend h.parity hw) =
      if 0 ∈ primitivePairs (x :: dp) (cmLabel b) ∨ c ≠ .SS then
        orderedPaintings dp b w.descendCM (some c) u
      else ∅ := by
    ext ρ
    rw [Finset.mem_image]
    have hi : (∃ t ∈ cmFibre h hw c u, cmDescend h.parity hw t = ρ) ↔
        (∃ t, cmDescend h.parity hw t = ρ) ∧ tailClass ρ = c ∧ ρ.signature = u := by
      constructor
      · rintro ⟨t,ht,rfl⟩
        exact ⟨⟨t,rfl⟩,(Finset.mem_filter.mp ht).2⟩
      · rintro ⟨⟨t,rfl⟩,ht⟩
        exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩, rfl⟩
    rw [hi, cmDescend_primitive h hw]
    by_cases hc : tailClass ρ = c
    · simp [orderedPaintings, hc]
      split <;> simp_all
    · split
      · simp [orderedPaintings, hc, Ne.symm hc]
      · simp [hc]
  rw [← Finset.card_image_of_injective _ (cmDescend_injective h.parity hw), he]
  split <;> rfl

/-- Every ordered coefficient of an allowed descended class counts its source fibre. -/
theorem cmFibre_coeff (h : OrbitInput (x :: dp) (cmLabel b))
    (hw : w ∈ selections (x :: dp) (cmLabel b)) (c : TailClass) (u : Exponent) :
    (cmFibre h hw c u).card =
      if 0 ∈ primitivePairs (x :: dp) (cmLabel b) ∨ c ≠ .SS then
        coeff ((byTail dp b w.descendCM).get c) u else 0 := by
  rw [cmFibre_card, ← byTail_card]
  rfl

end DualPart.Counting

namespace DualPart
open SignatureCounts BMSZ.Orbit

variable {dp : DualPart} {b : Bool} {w : PPSet} {x y z : ℕ}

/-- All nonempty diagrams admit each class. The two empty diagrams have
complementary supports, d for D and the other two classes for B. -/
theorem byTail_class_iff (h : OrbitInput dp (bdLabel b)) (hw : w ∈ selections dp (bdLabel b))
    (c : TailClass) :
    0 < ((byTail dp b w).get c).length ↔ dp ≠ [] ∨ (c = .DD ↔ b = false) := by
  by_cases hn : dp = []
  · subst dp
    rw [(prop_10_11_all h hw c).length_eq]
    cases b <;> cases c <;> decide
  · exact iff_of_true (byTail_positive h hw hn (some c)) (.inl hn)

theorem byTail_degreeSum (h : OrbitInput dp (bdLabel b)) (hw : w ∈ selections dp (bdLabel b))
    (s : Option TailClass) :
    degreeSum (orbitDim dp (bdLabel b)) ((byTail dp b w).seriesAt s) =
      ((byTail dp b w).seriesAt s).length :=
  degreeSum_eq fun _ hu ↦ byTail_degree h hw hu

/-- Sum the actual ordered counts at the prescribed dimension, including zeros. -/
theorem sum_orderedPaintings (h : OrbitInput dp (bdLabel b)) (hw : w ∈ selections dp (bdLabel b))
    (s : Option TailClass) :
    let n := orbitDim dp (bdLabel b)
    ∑ i ∈ Finset.range (n+1), (orderedPaintings dp b w s (i,n-i)).card =
      evaluate ((byTail dp b w).seriesAt s) 1 1 := by
  simp only [← byTail_card, evaluate_one]
  exact byTail_degreeSum h hw s

/-- The specialization in Proposition 10.12 as a sum over the actual real forms. -/
theorem prop_10_12_signature_sum (h : OrbitInput (x :: dp) (cmLabel b))
    (hw : w ∈ selections (x :: dp) (cmLabel b)) :
    let n := orbitDim dp (bdLabel b)
    Fintype.card (Paintings (x :: dp) (cmLabel b) w) =
      classSum (decide (0 ∈ primitivePairs (x :: dp) (cmLabel b)))
        (fun c ↦ ∑ i ∈ Finset.range (n+1),
          (orderedPaintings dp b w.descendCM (some c) (i,n-i)).card) := by
  rw [prop_10_12_all h hw, readCM_classSum]
  simp only [sum_orderedPaintings (cm_orbit_tail h) (cm_selection h hw), evaluate_one,
    Triple.seriesAt]

end DualPart

namespace DualPart.Counting
open SignatureCounts

variable {dp : DualPart} {b : Bool} {w v : PPSet} {x : ℕ}

/-- Independence of the joint class and signature distribution after descent. -/
theorem cmFibre_independent (h : OrbitInput (x :: dp) (cmLabel b))
    (hw : w ∈ selections (x :: dp) (cmLabel b)) (hv : v ∈ selections (x :: dp) (cmLabel b))
    (c : TailClass) (u : Exponent) :
    (cmFibre h hw c u).card = (cmFibre h hv c u).card := by
  rw [cmFibre_coeff, cmFibre_coeff]
  split
  · exact ((prop_10_11_all (cm_orbit_tail h) (cm_selection h hw) c).trans
      (prop_10_11_all (cm_orbit_tail h) (cm_selection h hv) c).symm).count_eq u
  · rfl

theorem sum_cmFibre (h : OrbitInput (x :: dp) (cmLabel b))
    (hw : w ∈ selections (x :: dp) (cmLabel b)) (c : TailClass) :
    let n := orbitDim dp (bdLabel b)
    ∑ i ∈ Finset.range (n+1), (cmFibre h hw c (i,n-i)).card =
      if 0 ∈ primitivePairs (x :: dp) (cmLabel b) ∨ c ≠ .SS then
        evaluate ((byTail dp b w.descendCM).get c) 1 1 else 0 := by
  dsimp only
  split
  · next hc =>
    simp only [cmFibre_card, ite_eq_left hc]
    exact sum_orderedPaintings (cm_orbit_tail h) (cm_selection h hw) (some c)
  · next hc => simp [cmFibre_card, hc]

/-- The class support of the descended image, including both terminal cases. -/
theorem cmFibre_nonempty_iff (h : OrbitInput (x :: dp) (cmLabel b))
    (hw : w ∈ selections (x :: dp) (cmLabel b)) (c : TailClass) :
    (∃ u, (cmFibre h hw c u).Nonempty) ↔
      (0 ∈ primitivePairs (x :: dp) (cmLabel b) ∨ c ≠ .SS) ∧
        (dp ≠ [] ∨ (c = .DD ↔ b = false)) := by
  simp only [← Finset.card_pos, cmFibre_coeff]
  rw [← byTail_class_iff (cm_orbit_tail h) (cm_selection h hw)]
  by_cases hc : 0 ∈ primitivePairs (x :: dp) (cmLabel b) ∨ c ≠ .SS
  · simp only [hc, ↓reduceIte, true_and, coeff, List.count_pos_iff, List.length_pos_iff]
    exact ⟨fun ⟨u, hu⟩ he ↦ by simp [he] at hu, List.exists_mem_of_ne_nil _⟩
  · simp [hc]

/-- Thus occurrence of s in the image recovers the primitive test exactly. -/
theorem cmFibre_s_iff (h : OrbitInput (x :: dp) (cmLabel b))
    (hw : w ∈ selections (x :: dp) (cmLabel b)) :
    (∃ u, (cmFibre h hw .SS u).Nonempty) ↔ 0 ∈ primitivePairs (x :: dp) (cmLabel b) := by
  rw [cmFibre_nonempty_iff, cm_primitive_iff h]
  cases b <;> simp

end DualPart.Counting

namespace DualPart
open SignatureCounts

variable {dp : DualPart} {b : Bool} {w : PPSet} {a x y : ℕ}

/-- What remains of a candidate for Proposition 10.11 when only ordered
signatures of the original real dimension are summed. -/
theorem proposed_degreeSum (h : OrbitInput (x :: y :: dp) (bdLabel b))
    (hw : w ∈ selections (x :: y :: dp) (bdLabel b)) (z : ℕ) (s : Option TailClass) :
    degreeSum (orbitDim (x :: y :: dp) (bdLabel b)) (proposedSeries x y dp b w z s) =
      if z = y-1 then ((byTail (x :: y :: dp) b w).seriesAt s).length else 0 := by
  rw [← byTail_degreeSum h hw s]
  unfold degreeSum
  have he (i : ℕ) (hi : i ∈ Finset.range (orbitDim (x :: y :: dp) (bdLabel b)+1)) :=
    proposed_coefficient h hw z s
      (u := (i, orbitDim (x :: y :: dp) (bdLabel b)-i))
      (Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
  rw [Finset.sum_congr rfl he]
  split <;> simp_all

/-- First apply Proposition 10.12 to the input with leading row a, then
Proposition 10.11 at the next two rows x,y. The inner selection in the
latter step has undergone both removals of a primitive-pair decision. -/
def cmAfterStep (a x y : ℕ) (dp : DualPart) (b : Bool) (w : PPSet) (z : ℕ)
    (read : Terms → ℕ) : ℕ :=
  classSum (decide (0 ∈ primitivePairs (a :: x :: y :: dp) (cmLabel b)))
    (fun c ↦ read (proposedSeries x y dp b w.descendCM z (some c)))

/-- In the specialization (1,1) the common shift drops out for every input. -/
theorem cmAfterStep_one (h : OrbitInput (a :: x :: y :: dp) (cmLabel b))
    (hw : w ∈ selections (a :: x :: y :: dp) (cmLabel b)) (z : ℕ) :
    cmAfterStep a x y dp b w z (fun l ↦ evaluate l 1 1) =
      Fintype.card (Paintings (a :: x :: y :: dp) (cmLabel b) w) := by
  rw [prop_10_12_all h hw, readCM_classSum, cmAfterStep]
  simp only [evaluate_one, proposed_mass (cm_orbit_tail h) (cm_selection h hw), Triple.seriesAt]

/-- Summing only the prescribed dimension instead gives zero at every wrong shift. -/
theorem cmAfterStep_degreeSum (h : OrbitInput (a :: x :: y :: dp) (cmLabel b))
    (hw : w ∈ selections (a :: x :: y :: dp) (cmLabel b)) (z : ℕ) :
    cmAfterStep a x y dp b w z (degreeSum (orbitDim (x :: y :: dp) (bdLabel b))) =
      if z = y-1 then Fintype.card (Paintings (a :: x :: y :: dp) (cmLabel b) w) else 0 := by
  rw [prop_10_12_all h hw, readCM_classSum, cmAfterStep]
  simp only [proposed_degreeSum (cm_orbit_tail h) (cm_selection h hw), Triple.seriesAt]
  by_cases hz : z = y-1 <;> simp [hz, classSum]

theorem cmAfterStep_iff (h : OrbitInput (a :: x :: y :: dp) (cmLabel b))
    (hw : w ∈ selections (a :: x :: y :: dp) (cmLabel b)) (z : ℕ) :
    cmAfterStep a x y dp b w z (degreeSum (orbitDim (x :: y :: dp) (bdLabel b))) =
      cmAfterStep a x y dp b w z (fun l ↦ evaluate l 1 1) ↔ z = y-1 := by
  rw [cmAfterStep_degreeSum h hw, cmAfterStep_one h hw]
  split
  · next hz => simp [hz]
  · next hz => simp [hz, (prop_10_12_positive h hw).ne]

/-- In particular, the exponent printed for the smaller B or D diagram
can be used with a sum over its real forms only in the following range. -/
theorem cmAfterStep_printed_iff (h : OrbitInput (a :: x :: y :: dp) (cmLabel b))
    (hw : w ∈ selections (a :: x :: y :: dp) (cmLabel b)) :
    let z := printedExponent (x :: y :: dp) b
    cmAfterStep a x y dp b w z (degreeSum (orbitDim (x :: y :: dp) (bdLabel b))) =
      Fintype.card (Paintings (a :: x :: y :: dp) (cmLabel b) w) ↔
      y = (x :: y :: dp).length + (if 0 ∈ primitivePairs (x :: y :: dp) (bdLabel b)
        then 1 else 0) := by
  dsimp only
  rw [← cmAfterStep_one h hw (printedExponent _ b), cmAfterStep_iff h hw,
    printedExponent_eq_iff (cm_orbit_tail h)]

end DualPart
