import CombUnipotent.MYD.StandaloneLift
import CombUnipotent.CountingProof.BRule
import CombUnipotent.MYD.DException

/-!
# The special-shape path of standalone.compute_AC

On an extended parameter the decoration affects the twists, while the
descent of the painting is called without the optional selection argument.
Here the full shape tests are used at each recursive call. The Python
container and cache implementations are outside this mathematical model.
-/

noncomputable section
namespace BMSZ.Construction.LegacyAC
open DualPart

variable {dp : DualPart} {γ : RootType} {τ υ : PBP} {w : PPSet}

/-- The loop length in compute_PPidx after padding. -/
def pairs (dp : DualPart) (γ : RootType) :=
  let n := (regular dp).length
  if γ = .C ∨ γ = .M then (n+1)/2 else n/2

/-- Padded second entry of the ith pair, with Python's -1 in C and D. -/
def second (dp : DualPart) (γ : RootType) (i : ℕ) : ℤ :=
  let j := γ.pairStart i
  if j < (regular dp).length then ↑(row dp (j+1)) else if oddRows γ then -1 else 0

def indices (dp : DualPart) (γ : RootType) : PPSet :=
  (Finset.range (pairs dp γ)).filter fun i ↦
    (row dp (γ.pairStart i) : ℤ) > second dp γ i ∧ 0 ≤ second dp γ i

theorem indices_eq (h : GoodParity dp γ) : indices dp γ = primitivePairs dp γ := by
  ext i
  rw [indices,Finset.mem_filter,Finset.mem_range,mem_primitivePairs_of_goodParity h]
  have ht : i < pairs dp γ ↔ γ.pairStart i ≤ (regular dp).length := by
    cases γ <;> simp [pairs,RootType.pairStart] <;> omega
  rw [ht]
  by_cases hl : γ.pairStart i < (regular dp).length
  · have hp : 0 < row dp (γ.pairStart i + 1) := by
      simpa [row,List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl] using
        regular_pos dp _ (List.getElem_mem hl)
    simp [second,hl,hp,hl.le]
  have hz : row dp (γ.pairStart i + 1) = 0 := by
    simp [row,List.getD_eq_getElem?_getD,List.getElem?_eq_none (le_of_not_gt hl)]
  by_cases hu : γ.pairStart i ≤ (regular dp).length
  · cases ho : oddRows γ <;> simp [second,hl,hz,ho,hu]
  · have hy : row dp (γ.pairStart i) = 0 := by
      have hh : (regular dp).length ≤ γ.pairStart i - 1 := by omega
      simp [row,List.getD_eq_getElem?_getD,List.getElem?_eq_none hh]
    simp [hu,hz,hy]

theorem first_bd (hw : γ = .Bplus ∨ γ = .Bminus ∨ γ = .D) :
    w.HasPair γ 2 ↔ 0 ∈ w := by
  rcases hw with rfl|rfl|rfl <;> simp [PPSet.HasPair,RootType.pairStart]

/-- This dispatch uses the shape fallback of standalone.descent. -/
def left (τ : PBP) : ℕ → ℕ → DRCSymbol :=
  match τ.γ with
  | .Bplus => τ.fullDescentPaintL_BpM
  | .Bminus => τ.descentPaintL_BM
  | .D => τ.fullDescentPaintL_DC
  | .C => τ.descentPaintL_CD
  | .M => τ.descentPaintL_MB

def right (τ : PBP) : ℕ → ℕ → DRCSymbol :=
  match τ.γ with
  | .Bplus => τ.fullDescentPaintR_BpM
  | .Bminus => τ.descentPaintR_BM
  | .D => τ.descentPaintR_DC
  | .C => τ.descentPaintR_CD
  | .M => τ.descentPaintR_MB

theorem cells (ht : (τ,w) ∈ extended dp γ) (i j : ℕ) :
    left τ i j = τ.nextPaintP i j ∧ right τ i j = τ.nextPaintQ i j := by
  have hm := ((mem_extended _ _ _ _).mp ht).2
  have ha := (mem_atSelection _ _ _ _).mpr hm
  cases γ with
  | Bplus =>
    have hw : ∅ ∈ selections dp .Bplus := by simp [selections]
    obtain ⟨hl,hr⟩ := DualPart.Counting.fallback_B hm.1 hw ha i j
    obtain ⟨hp,hq⟩ := PBP.countingB_absent (.inl hm.1)
      (w := ∅) (by simp) i j
    simpa only [left,right,hm.1] using And.intro (hl.trans hp) (hr.trans hq)
  | D =>
    obtain ⟨_,he,hf⟩ := DualPart.Counting.D_heights ha (by simp)
    have := row_le dp (show 2 ≤ 3 by decide)
    have hn : ¬τ.has23_D := by unfold PBP.has23_D; omega
    simp only [left,right,hm.1,PBP.nextPaintP_D_eq_full hm.1 hn,PBP.nextPaintQ]
    exact ⟨trivial,trivial⟩
  | Bminus | C | M => simp [left,right,hm.1,PBP.nextPaintP,PBP.nextPaintQ]

def descend (τ : PBP) : Option PBP :=
  PBP.checkPaint τ.nextType (.onShape τ.nextShapeP (left τ)) (.onShape τ.nextShapeQ (right τ))

theorem descend_eq (ht : (τ,w) ∈ extended dp γ) : descend τ = some τ.descended := by
  have hl : left τ = τ.nextPaintP := funext fun i ↦ funext fun j ↦ (cells ht i j).1
  have hr : right τ = τ.nextPaintQ := funext fun i ↦ funext fun j ↦ (cells ht i j).2
  rw [descend,hl,hr]
  exact (τ.descend?_eq_some _).mpr τ.isDescent_descended

/-- One source term at a time, in the order of the two loops in compute_AC. -/
def loop (τ : PBP) (w : PPSet) (L : ACResult) : ACResult :=
  L.flatMap fun (c,E) ↦
    let F := if (τ.γ = .C ∨ τ.γ = .M) ∧ 0 ∈ w then E.twistBD (-1) (-1) else E
    (F.thetaLiftPublished τ.γ τ.signature.1 τ.signature.2).map fun G ↦
      (c, if (τ.γ = .Bplus ∨ τ.γ = .Bminus ∨ τ.γ = .D) ∧ τ.epsilon ≠ 0
        then G.twistBD 1 (-1) else G)

theorem loop_eq (τ : PBP) (w : PPSet) (L : ACResult) :
    loop τ w L = AC.stepPublished L τ.γ τ.signature.1 τ.signature.2 τ.epsilon w.epsilon := by
  have he : τ.epsilon ≠ 0 ↔ τ.epsilon = 1 := by omega
  simp only [loop,AC.stepPublished,he,PPSet.epsilon,ite_eq_left_iff,zero_ne_one]
  by_cases hc : (τ.γ = .C ∨ τ.γ = .M) ∧ 0 ∈ w <;>
    by_cases hd : (τ.γ = .Bplus ∨ τ.γ = .Bminus ∨ τ.γ = .D) ∧ τ.epsilon = 1 <;>
    simp [hc,hd,ACResult.thetaLiftPublished,ACResult.twistBD,List.flatMap_map,List.map_flatMap,
      Function.comp_def]

/-- Uncached outer-first recursion. The first empty painting stops the
recursion, even if its type is B or the input still carries a decoration. -/
def compute : ℕ → PBP → PPSet → Option ACResult
  | 0, τ, _ => some (AC.base τ.γ)
  | m+1, τ, w => (descend τ).bind fun υ ↦
    (compute m υ (w.descend τ.γ)).map (loop τ w)

theorem old_base (h : τ.depth = 0) (w : PPSet) : τ.oldCycle w = AC.base τ.γ := by
  have he := τ.cycle_empty w h
  rw [τ.cycle_from_old] at he
  simpa only [ACResult.relabel_involutive,AC.base_relabel] using
    congrArg (fun L : ACResult ↦ L.relabel τ.γ) he

theorem old_step (hd : τ.IsDescent υ) (hn : τ.depth ≠ 0) (w : PPSet) :
    τ.oldCycle w = loop τ w (υ.oldCycle (w.descend τ.γ)) := by
  have he := hd.cycle_step hn w
  have hr (L : ACResult) : L.relabel υ.γ = L.relabel τ.γ.dualDescent := by
    rw [hd.label,PBP.nextType]
    split
    · rename_i h
      rw [h]
      unfold PBP.descentType_M
      split <;> rfl
    · cases τ.γ <;> rfl
  rw [τ.cycle_from_old,υ.cycle_from_old,hr,AC.step_relabel] at he
  have hw (L : ACResult) :
      AC.stepPublished L τ.γ τ.signature.1 τ.signature.2 τ.epsilon
        (if τ.γ = .C ∨ τ.γ = .M then w.epsilon else 0) = loop τ w L := by
    rw [loop_eq]
    cases τ.γ <;> simp [AC.stepPublished]
  rw [hw] at he
  simpa only [ACResult.relabel_involutive] using congrArg (fun L : ACResult ↦ L.relabel τ.γ) he

theorem compute_eq (ht : (τ,w) ∈ extended dp γ) :
    compute τ.depth τ w = some (τ.oldCycle w) := by
  generalize hd : τ.depth = m
  induction m generalizing dp γ τ w with
  | zero => rw [compute,old_base hd]
  | succ m ih =>
    have hd' := τ.isDescent_descended
    have hn : τ.depth ≠ 0 := by omega
    have hh := (mem_extended _ _ _ _).mp ht
    have hr := descend_mem_extended ht hd'
    rw [← hh.2.1] at hr
    have hs : τ.descended.depth = m := by have := hd'.depth hn; omega
    rw [compute,descend_eq ht,Option.bind_some,ih hr hs,Option.map_some,old_step hd' hn]

/-- Applying the outer involution to this complete historical recursion
recovers the corrected list, preserving term order and coefficients. -/
theorem corrected (ht : (τ,w) ∈ extended dp γ) :
    (compute τ.depth τ w).map (fun L ↦ L.relabel γ) = some (τ.cycle w) := by
  rw [compute_eq ht,Option.map_some,τ.cycle_from_old,((mem_extended _ _ _ _).mp ht).2.1]

end BMSZ.Construction.LegacyAC
