import CombUnipotent.MYD.LegacyOrthogonalWords

/-!
# Testing the complete output of the original orthogonal descent

The tuple updates are compared with the selected painting in Counting.
The final filtering step cannot conceal or create any discrepancy.
-/

noncomputable section
namespace BMSZ.Construction.LegacySelection
open DualPart DualPart.Counting
open BMSZ.Counting.LegacyFill BMSZ.Counting.LegacyTwist

variable {x : ℕ} {dp : DualPart} {w : PPSet} {b : Bool}

theorem filtered (D : PaintedYoungDiagram) :
    (tuple D).filter (· != []) = tuple D := by
  apply List.filter_eq_self.mpr
  intro a ha
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
  have hm : (0,j) ∈ D.shape := YoungDiagram.mem_iff_lt_rowLen.mpr (List.mem_range.mp hj)
  have hp : 0 < (column D j).length := by
    rw [column_length]
    exact YoungDiagram.mem_iff_lt_colLen.mp hm
  simpa using List.ne_nil_of_length_pos hp

def finish (z : Tuples × RootType) : Tuples × RootType := (regPacked z.1,z.2)

theorem finishB (t : PBP) (s : Bool) :
    finish (runB t.γ s (packed t)) = runB t.γ s (packed t) := by
  unfold runB
  rw [runNaive_eq,packed_tuple t.naive]
  simp only [finish,regPacked,edit_tuple,filtered]

theorem finishD {t : PBP} (hd : t.γ = .D) (s : Bool) :
    finish (runD s (packed t)) = runD s (packed t) := by
  unfold runD
  rw [← hd,runNaive_eq,packed_tuple t.naive]
  simp only [finish,regPacked,edit_tuple,filtered]

theorem same_target (h : OrbitInput (x :: dp) (bdLabel b))
    (hw : w ∈ selections (x :: dp) (bdLabel b)) (t : BD (x :: dp) b w) :
    t.val.naive.P.shape = (bdDescend h hw t).val.P.shape ∧
    t.val.naive.Q.shape = (bdDescend h hw t).val.Q.shape ∧
    t.val.naive.γ = (bdDescend h hw t).val.γ := by
  obtain ⟨hp,hq⟩ := bdDescend_shapes h hw t
  rw [hp,hq,t.val.isDescent_descended.shapeP,t.val.isDescent_descended.shapeQ,
    PBP.naive_P,PBP.naive_Q,PBP.naive_label,(bdDescend h hw t).property.1]
  refine ⟨rfl,rfl,?_⟩
  have ho := t.ordinary_eq
  cases b <;> cases hg : t.val.γ <;>
    simp [PBP.nextType,hg,PBP.descentType,bdLabel,cmLabel,BMSZ.Orbit.ordinary] at ho ⊢

def trueOutput (h : OrbitInput (x :: dp) (bdLabel b))
    (hw : w ∈ selections (x :: dp) (bdLabel b)) (t : BD (x :: dp) b w) : Tuples × RootType :=
  (packed (bdDescend h hw t).val,(bdDescend h hw t).val.γ)

theorem runB_iff (h : OrbitInput (x :: dp) (bdLabel true))
    (hw : w ∈ selections (x :: dp) (bdLabel true)) (t : BD (x :: dp) true w) (k : ℕ) :
    finish (runB t.val.γ (decide (k ∈ w)) (packed t.val)) = trueOutput h hw t ↔
      ¬missedB t.val w k := by
  have hb := ((bd_cases t.ordinary_eq).resolve_right (by simp)).2
  obtain ⟨hp,hq,hg⟩ := same_target h hw t
  rw [finishB,runB,runNaive_eq,trueOutput,packed_tuple t.val.naive,
    packed_tuple (bdDescend h hw t).val,← changedB_iff h hw t]
  simp only [Prod.mk.injEq,edit_iff _ hp,edit_iff _ hq,patchLB_eq w k _ _ hb,
    patchRB_eq w k _ _ hb,hg,and_true,changedB,not_or,not_exists,not_and,not_not]

theorem unchanged_right (h : OrbitInput (x :: dp) (bdLabel false))
    (hw : w ∈ selections (x :: dp) (bdLabel false)) (t : BD (x :: dp) false w) :
    t.val.naive.Q = (bdDescend h hw t).val.Q := by
  have hd : t.val.γ = .D := t.dPaint.property.1
  have hs := (same_target h hw t).2.1
  apply PaintedYoungDiagram.ext' hs
  funext i j
  by_cases hm : (i,j) ∈ (bdDescend h hw t).val.Q.shape
  · rw [(t.val.naive_D hd _ _).2,(D_cells h hw t i j).2 hm]
    rfl
  · rw [(bdDescend h hw t).val.Q.paint_outside _ _ hm,
      t.val.naive.Q.paint_outside _ _ (by rwa [hs])]

theorem runD_iff (h : OrbitInput (x :: dp) (bdLabel false))
    (hw : w ∈ selections (x :: dp) (bdLabel false)) (t : BD (x :: dp) false w) (k : ℕ) :
    finish (runD (decide (k ∈ w)) (packed t.val)) = trueOutput h hw t ↔
      ¬missedD t.val w k := by
  have hd : t.val.γ = .D := t.dPaint.property.1
  obtain ⟨hp,_,hg⟩ := same_target h hw t
  rw [finishD hd,runD,← hd,runNaive_eq,trueOutput,packed_tuple t.val.naive,
    packed_tuple (bdDescend h hw t).val,← changedD_iff h hw t]
  simp only [Prod.mk.injEq,edit_iff _ hp,unchanged_right h hw t,patchD_eq w k _ _ hd,
    hg,and_true,changedD,not_exists,not_and,not_not]

/-- The flags used when the optional argument is omitted. -/
def inferB (a : Tuples) : Bool :=
  decide ((a.2.getD 1 []).length ≥ (a.1.getD 0 []).length + 2)

def inferD (a : Tuples) : Bool :=
  decide ((a.1.getD 1 []).length ≥ (a.2.getD 0 []).length + 2)

def flag (k : ℕ) (wp : Option PPSet) (fallback : Bool) : Bool :=
  match wp with
  | none => fallback
  | some u => decide (k ∈ u)

def callB (γ : RootType) (a : Tuples) (wp : Option PPSet) (k : ℕ := 1) :=
  finish (runB γ (flag k wp (inferB a)) a)

def callD (a : Tuples) (wp : Option PPSet) (k : ℕ := 1) :=
  finish (runD (flag k wp (inferD a)) a)

theorem defaultB (h : OrbitInput (x :: dp) (bdLabel true))
    (hw : w ∈ selections (x :: dp) (bdLabel true)) (t : BD (x :: dp) true w) :
    callB t.val.γ (packed t.val) none = trueOutput h hw t := by
  change finish (runB t.val.γ (inferB (packed t.val)) (packed t.val)) = _
  by_cases hf : inferB (packed t.val) = true
  · have hl : t.val.P.shape.colLen 0 < t.val.Q.shape.colLen 1 := by
      simp only [inferB,packed_tuple,tuple_height,decide_eq_true_eq] at hf
      omega
    have hb := ((bd_cases t.ordinary_eq).resolve_right (by simp)).2
    have hs : w ∈ selections (x :: dp) t.val.γ := by
      rw [selections_of_ordinary t.ordinary_eq]
      exact hw
    have hz := (B_short_iff hb hs (mem_bdList.mp t.property).2).mp hl
    have he : inferB (packed t.val) = decide (0 ∈ w) := by simp [hz,hf]
    rw [he,runB_iff h hw t]
    exact fun he ↦ he.2.1 hz
  · let k := w.sup id + 1
    have hk : k ∉ w := by
      intro he
      have hi : k ≤ w.sup id := Finset.le_sup (f := id) he
      exact Nat.not_succ_le_self _ hi
    have hz : inferB (packed t.val) = decide (k ∈ w) := by simp [hk,hf]
    rw [hz,runB_iff h hw t]
    exact fun he ↦ hk he.2.2.1

theorem defaultD (h : OrbitInput (x :: dp) (bdLabel false))
    (hw : w ∈ selections (x :: dp) (bdLabel false)) (t : BD (x :: dp) false w) :
    callD (packed t.val) none = trueOutput h hw t := by
  have hz : inferD (packed t.val) = decide (0 ∈ w) := by
    have he := D_has23_iff h hw t
    unfold PBP.has23_D at he
    simp only [inferD,packed_tuple,tuple_height,he]
  change finish (runD (inferD (packed t.val)) _) = _
  rw [hz,runD_iff]
  unfold missedD
  tauto

theorem checkedB (h : OrbitInput (x :: dp) (bdLabel true))
    (hw : w ∈ selections (x :: dp) (bdLabel true)) (t : BD (x :: dp) true w) :
    callB t.val.γ (packed t.val) (some w) 0 = callB t.val.γ (packed t.val) none ∧
    (callB t.val.γ (packed t.val) (some w) = callB t.val.γ (packed t.val) none ↔
      ¬missedB t.val w 1) := by
  rw [defaultB h hw t]
  exact ⟨(runB_iff h hw t 0).mpr (by unfold missedB; tauto),runB_iff h hw t 1⟩

theorem checkedD (h : OrbitInput (x :: dp) (bdLabel false))
    (hw : w ∈ selections (x :: dp) (bdLabel false)) (t : BD (x :: dp) false w) :
    callD (packed t.val) (some w) 0 = callD (packed t.val) none ∧
    (callD (packed t.val) (some w) = callD (packed t.val) none ↔ ¬missedD t.val w 1) := by
  rw [defaultD h hw t]
  exact ⟨(runD_iff h hw t 0).mpr (by unfold missedD; tauto),runD_iff h hw t 1⟩

end BMSZ.Construction.LegacySelection
