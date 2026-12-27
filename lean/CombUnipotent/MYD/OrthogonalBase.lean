import CombUnipotent.MYD.BDQuasiImage

/-! # Construction, Lemma 11.1, on the actual extended orthogonal inputs

The first row condition is imposed on the BV diagram. In type B both labels are
included. The zero-dimensional D diagram is represented by the empty list.
-/

namespace DualPart
open BMSZ.Orbit BMSZ.Orbit.SYD SignatureCounts
variable {dp : DualPart} {b : Bool} {τ σ : PBP} {w v : PPSet}

/-- Columns of the BV dual, indexed by positive row lengths of its marked diagrams. -/
theorem bv_first_row {γ : RootType} (h : OrbitInput dp γ) :
    (bvDiagram h).rowLen 0 = (bvCols dp γ).length := by
  rw [← YoungDiagram.length_colLens, bvDiagram_columns]

theorem bd_zero_columns (h : OrbitInput dp (bdLabel b)) :
    (bvDiagram h).rowLen 0 = 0 ↔ b = false ∧ dp = [] := by
  rw [bv_first_row]
  cases b <;> cases dp <;> simp [bdLabel, bvCols]

private theorem bvPairs_nil_iff (xs : DualPart) :
    bvPairs xs = [] ↔ xs = [] ∨ xs = [1] := by
  match xs with
  | [] => simp [bvPairs]
  | [x] =>
    by_cases he : x = 1
    · simp [he, bvPairs]
    simp [bvPairs, he]; split <;> simp
  | x :: y :: ys => simp [bvPairs]; split <;> simp

/-- The dual partitions occurring in the positive-dimensional part of Lemma 11.1. -/
theorem bd_one_column (h : OrbitInput dp (bdLabel b)) :
    (bvDiagram h).rowLen 0 = 1 ↔
      (b = true ∧ dp.length ≤ 1) ∨ (b = false ∧ ∃ x, dp = [x, 1]) := by
  rw [bv_first_row]
  cases dp with
  | nil => cases b <;> simp [bdLabel, bvCols, bvPairs]
  | cons x xs =>
    cases b with
    | true =>
      have he : xs ≠ [1] := by
        rintro rfl
        have : 1 % 2 = 0 := h.tail.head_mod
        contradiction
      simp [bdLabel, bvCols, bvPairs_nil_iff, he]
    | false =>
      have he : xs ≠ [] := by
        rintro rfl
        have := h.length_D rfl
        simp at this
      simp [bdLabel, bvCols, bvPairs_nil_iff, he]

/-- The selected pairs disappear and the descended painting is a base. -/
theorem BDParam.column_base (t : BDParam dp b τ w) (h : OrbitInput dp (bdLabel b))
    (hw : (bvDiagram h).rowLen 0 = 1) :
    τ.HasTail ∧ τ.descended.depth = 0 ∧ w = ∅ := by
  have hc := t.choice
  rcases (bd_one_column h).mp hw with ⟨rfl, hl⟩ | ⟨rfl, x, rfl⟩
  · obtain ⟨_, ht, hu, _⟩ := b_one_data h hl t.paint
    exact ⟨ht, hu, by simpa [choices_one_B h hl] using hc⟩
  · exact ⟨bd_tail h t.paint, (t.last_D h).1, by simpa [choices_last_D h] using hc⟩

/-- Formula for the signed entry, with an optional determinant bit. -/
def bdEntry (τ : PBP) (e : Fin 2) : ℤ × ℤ :=
  lemma_11_1_signed_first_entry τ.signature.1 τ.signature.2 τ.epsilon e

theorem BDParam.column_cycle (t : BDParam dp b τ w) (h : OrbitInput dp (bdLabel b))
    (hw : (bvDiagram h).rowLen 0 = 1) (e : Fin 2) :
    (τ.cycle w).pre e = [(1, [bdEntry τ e])] := by
  obtain ⟨ht, hu, _⟩ := t.column_base h hw
  exact PBP.last_signed ht hu w e

/-- The full cycle is a single marked diagram. Its row function includes the
zero pair at length one when the D diagram is empty. -/
theorem lemma_11_1_a (h : OrbitInput dp (bdLabel b)) (hw : (bvDiagram h).rowLen 0 ≤ 1)
    (t : BDParam dp b τ w) :
    ∃ E : ILS, IsDiagram dp (bdLabel b) E ∧ τ.cycle w = [(1, E)] ∧
      E.marked = ILS.marked [(↑τ.signature.1,
        if τ.epsilon = 1 then -(τ.signature.2 : ℤ) else ↑τ.signature.2)] := by
  have hd (E : ILS) (he : τ.cycle w = [(1, E)]) : IsDiagram dp (bdLabel b) E :=
    (cycle_diagram (h.of_ordinary t.type.symm) t.mem (r := (1, E))
      (by rw [he]; exact List.mem_singleton_self _)).of_ordinary t.type
  rcases Nat.eq_zero_or_pos ((bvDiagram h).rowLen 0) with hz | hp
  · obtain ⟨rfl, rfl⟩ := (bd_zero_columns h).mp hz
    obtain ⟨rfl, rfl⟩ := t.empty_D h
    have he : emptyD.cycle ∅ = [(1, [])] :=
      emptyD.cycle_empty _ (emptyD.depth_zero.mpr ⟨rfl, rfl⟩)
    refine ⟨[], hd _ he, he, ?_⟩
    exact (ILS.marked_pad []).symm
  · have he := t.column_cycle h (by omega) 0
    rw [ACResult.pre_zero] at he
    exact ⟨_, hd _ he, he, rfl⟩

/-- Read the signed first row from the computed cycle, including the determinant twist. -/
def bdFirstMark (a : BDExt dp b × Fin 2) : ℤ × ℤ :=
  mark (((a.1.val.1.cycle a.1.val.2).pre a.2).headD (0, [])).2

theorem bdFirstMark_eq (h : OrbitInput dp (bdLabel b)) (hw : (bvDiagram h).rowLen 0 = 1)
    (a : BDExt dp b × Fin 2) : bdFirstMark a = bdEntry a.1.val.1 a.2 := by
  rw [bdFirstMark, a.1.prop.column_cycle h hw]
  rfl

theorem bdFirstMark_mem (h : OrbitInput dp (bdLabel b)) (hw : (bvDiagram h).rowLen 0 = 1)
    (a : BDExt dp b × Fin 2) : bdFirstMark a ∈ SignTargetSet (bvDiagram h).card := by
  rw [bdFirstMark_eq h hw, bvDiagram_card]
  apply lemma_11_1_signed_first_entry_mem_SignTargetSet
  have he := extended_dimension (h.of_ordinary a.1.prop.type.symm) a.1.prop.mem
  have hd : orbitDim dp a.1.val.1.γ = orbitDim dp (bdLabel b) := by
    rcases bd_cases a.1.prop.type with ⟨rfl, hg | hg⟩ | ⟨rfl, hg⟩ <;> rw [hg] <;> rfl
  exact he.trans hd

/-- The map of Lemma 11.1(b), with both B labels in the domain. -/
def signedFirstBD (h : OrbitInput dp (bdLabel b)) (hw : (bvDiagram h).rowLen 0 = 1)
    (a : BDExt dp b × Fin 2) : SignTargetSet (bvDiagram h).card :=
  ⟨bdFirstMark a, bdFirstMark_mem h hw a⟩

private theorem bd_first_injective (h : OrbitInput dp (bdLabel b))
    (hw : (bvDiagram h).rowLen 0 = 1) : Function.Injective (signedFirstBD h hw) := by
  rintro ⟨⟨⟨τ, w⟩, t⟩, e⟩ ⟨⟨⟨σ, v⟩, s⟩, f⟩ he
  change BDParam dp b τ w at t
  change BDParam dp b σ v at s
  have hz := congrArg Subtype.val he
  simp only [signedFirstBD, bdFirstMark_eq h hw] at hz
  have hp : ((τ.cycle w).pre e).Perm ((σ.cycle v).pre f) := by
    rw [t.column_cycle h hw, s.column_cycle h hw, hz]
  have hn : b = true ∨ dp ≠ [] := by
    rcases (bd_one_column h).mp hw with ⟨rfl, _⟩ | ⟨rfl, x, rfl⟩ <;> simp
  obtain ⟨rfl, hc⟩ := t.cancel s h (fun _ ↦ hn) (fun _ ↦ hn) hp
  have ha : τ = σ ∧ w = v := by
    rcases (bd_one_column h).mp hw with ⟨rfl, hl⟩ | ⟨rfl, x, rfl⟩
    · exact t.one_B s h hl hc
    obtain ⟨ht, ht'⟩ := t.last_D h
    obtain ⟨hs, hs'⟩ := s.last_D h
    exact t.last s h hn hc (PBP.empty_eq ht hs (ht'.trans hs'.symm)) (choices_last_D h)
  obtain ⟨rfl, rfl⟩ := ha
  rfl

theorem bd_column_diagram (h : OrbitInput dp (bdLabel b)) (hw : (bvDiagram h).rowLen 0 = 1)
    {z : ℤ × ℤ} (hz : z ∈ SignTargetSet (bvDiagram h).card) :
    IsDiagram dp (bdLabel b) [z] := by
  have hl := (bv_first_row h).symm.trans hw
  have ho : ILS.IsOrthogonal [z] := by
    intro i hi he
    rw [List.length_singleton] at hi
    omega
  refine ⟨by cases b <;> exact ho, ?_, hl.symm⟩
  have hn : bvCols dp (bdLabel b) = [z.1.natAbs + z.2.natAbs] := by
    obtain ⟨k, hk⟩ := List.length_eq_one_iff.mp hl
    have hs := (bvCols_spec h).dimension
    rw [hk, List.sum_singleton] at hs
    rw [hk, show z.1.natAbs + z.2.natAbs = (bvDiagram h).card from hz, bvDiagram_card, hs]
  rw [hn]
  intro i
  simp [ILS.unmark, cols, rows]

private theorem bd_first_surjective (h : OrbitInput dp (bdLabel b))
    (hw : (bvDiagram h).rowLen 0 = 1) : Function.Surjective (signedFirstBD h hw) := by
  rintro ⟨z, hz⟩
  have hd := bd_column_diagram h hw hz
  have hr : HasBDPreimage dp b [z] := by
    rcases (bd_one_column h).mp hw with ⟨rfl, hl⟩ | ⟨rfl, x, rfl⟩
    · exact preimage_one_B h hl hd
    · exact preimage_last_D h hd
  obtain ⟨τ, w, e, ht, _, he⟩ := hr
  refine ⟨(⟨(τ, w), ht⟩, e), Subtype.ext ?_⟩
  change mark (((τ.cycle w).pre e).headD (0, [])).2 = z
  rw [he]
  rfl

/-- Construction, Lemma 11.1(b). No assumed injection or cardinality equality. -/
theorem lemma_11_1_b (h : OrbitInput dp (bdLabel b)) (hw : (bvDiagram h).rowLen 0 = 1) :
    Function.Bijective (signedFirstBD h hw) :=
  ⟨bd_first_injective h hw, bd_first_surjective h hw⟩

/-- A first mark has the full orbit size exactly in the range of Lemma 11.1(a). -/
theorem IsDiagram.first_mark_full {γ : RootType} {E : ILS} (hd : IsDiagram dp γ E)
    (h : OrbitInput dp γ) :
    mark E ∈ SignTargetSet (bvDiagram h).card ↔ (bvDiagram h).rowLen 0 ≤ 1 := by
  change (mark E).1.natAbs + (mark E).2.natAbs = _ ↔ _
  rw [hd.head_size, bvDiagram_card, ← (bvCols_spec h).dimension, bv_first_row]
  have hp := (bvCols_spec h).positive
  generalize bvCols dp γ = cs at hp ⊢
  cases cs with
  | nil => simp
  | cons x xs =>
    cases xs with
    | nil => simp [second]
    | cons y ys =>
      have := hp y (by simp)
      simp only [List.length_cons, first_cons, second_cons, List.sum_cons]
      omega

/-- The BV dual of the all-ones D partition has width `2*m+1`. -/
theorem bvCols_ones_D (m : ℕ) :
    bvCols (List.replicate (2*m+2) 1) .D = 2 :: List.replicate (2*m) 1 := by
  change 2 :: bvPairs (List.replicate (2*m+1) 1) = _
  congr 1
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.mul_succ, List.replicate_succ, List.replicate_succ, bvPairs]
    rw [ite_eq_left rfl, ih]
    rfl

/-- Although the all-ones cardinality agrees, for `m > 0` every signed first
entry misses the target. This applies to every term of every computed cycle. -/
theorem signed_ones_D_outside {m : ℕ} (hm : 0 < m)
    (t : (τ, w) ∈ extended (List.replicate (2*m+2) 1) .D) {r : ℤ × ILS}
    (hr : r ∈ τ.cycle w) (e : Fin 2) :
    mark (r.2.innerPreTwist e) ∉ SignTargetSet (2*m+2) := by
  have h : OrbitInput (List.replicate (2*m+2) 1) .D :=
    ⟨replicate_one_sortedGE _, by simp, by simp [GoodParity, oddRows], by simp, by simp⟩
  have hn : (bvDiagram h).card = 2*m+2 := by
    rw [bvDiagram_card, ← (bvCols_spec h).dimension, bvCols_ones_D]
    simp [List.sum_replicate, Nat.add_comm]
  rw [← hn, ((cycle_diagram h t hr).det (.inr rfl) e).first_mark_full h, bv_first_row,
    bvCols_ones_D, List.length_cons, List.length_replicate]
  omega

end DualPart
