import CombUnipotent.MYD.CheckPaint
import CombUnipotent.MYD.PaintedChain

/-!
# Computing the cycle from the two paintings and the selected primitive pairs

Descent uses the special shapes of (3.7). We stop at the first empty painting
as in standalone.compute_AC. The file DescentTotal proves that all PBP
checks succeed. Nonemptiness of the resulting cycle is a separate question.
-/

namespace PBP

/-- Construct the descent of §3.3. The finite test checks both paintings. -/
def descend? (τ : PBP) : Option PBP :=
  checkPaint τ.nextType (.onShape τ.nextShapeP τ.nextPaintP) (.onShape τ.nextShapeQ τ.nextPaintQ)

theorem descend?_eq_some (τ υ : PBP) : τ.descend? = some υ ↔ τ.IsDescent υ := by
  rw [descend?, checkPaint_eq_some, PaintedYoungDiagram.onShape_eq_iff,
    PaintedYoungDiagram.onShape_eq_iff]
  exact ⟨fun ⟨a, ⟨b, c⟩, d, e⟩ ↦ ⟨a, b, d, c, e⟩, fun h ↦
    ⟨h.label, ⟨h.shapeP, h.paintP⟩, h.shapeQ, h.paintQ⟩⟩

theorem IsDescent.unique {τ υ ρ : PBP} (h : τ.IsDescent υ) (k : τ.IsDescent ρ) : υ = ρ :=
  Option.some.inj (((τ.descend?_eq_some υ).mpr h).symm.trans ((τ.descend?_eq_some ρ).mpr k))

/-- Number of alternating column removals to reach two empty shapes. An empty
column on the selected side can consume one step before the other side shrinks. -/
def depth (τ : PBP) : ℕ :=
  let m := 2 * (τ.P.shape.row 0).card
  let n := 2 * (τ.Q.shape.row 0).card
  if descentSide τ.γ = .L then max (m - 1) n else max m (n - 1)

private theorem width_shift (μ : YoungDiagram) :
    μ.shiftLeft.rowLen 0 = μ.rowLen 0 - 1 := by
  have h (j : ℕ) : j < μ.shiftLeft.rowLen 0 ↔ j + 1 < μ.rowLen 0 := by
    rw [← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_shiftLeft,
      YoungDiagram.mem_iff_lt_rowLen]
  have := h (μ.rowLen 0 - 1)
  have := h (μ.shiftLeft.rowLen 0)
  omega

private theorem width_zero (μ : YoungDiagram) : μ.rowLen 0 = 0 ↔ μ = ⊥ := by
  have h : 0 < μ.rowLen 0 ↔ (0, 0) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.symm
  constructor
  · intro he
    apply le_bot_iff.mp
    intro x hx
    have hm : (0, 0) ∈ μ := μ.isLowerSet (show (0, 0) ≤ x from bot_le) hx
    exact False.elim ((h.mpr hm).ne' he)
  · rintro rfl
    exact Nat.eq_zero_of_not_pos (fun ht ↦ YoungDiagram.notMem_bot _ (h.mp ht))

theorem depth_zero (τ : PBP) : τ.depth = 0 ↔ τ.P.shape = ⊥ ∧ τ.Q.shape = ⊥ := by
  rw [← width_zero, ← width_zero]
  unfold depth
  simp only [← YoungDiagram.rowLen_eq_card]
  split <;> rw [Nat.max_eq_zero_iff] <;> omega

/-- At every non-base step the depth decreases by exactly one. -/
theorem IsDescent.depth {τ υ : PBP} (h : τ.IsDescent υ) (hn : τ.depth ≠ 0) :
    υ.depth + 1 = τ.depth := by
  have hs : descentSide υ.γ ≠ descentSide τ.γ := by
    rw [h.label]
    rcases τ.isLiftFrom_nextType with he | he
    · rw [he]; cases τ.γ <;> decide
    · rw [he]; cases τ.nextType <;> decide
  unfold PBP.depth at hn ⊢
  simp only [← YoungDiagram.rowLen_eq_card] at hn ⊢
  rw [h.shapeP, h.shapeQ, nextShapeP, nextShapeQ]
  cases hu : descentSide υ.γ <;> cases ht : descentSide τ.γ <;>
    simp only [hu, ht, reduceCtorEq, if_false, if_true, width_shift] at hn hs ⊢ <;>
    first | contradiction | omega

private def descendN : ℕ → PBP → Option (PBP × List PBP)
  | 0, τ => some (τ, [])
  | n + 1, τ => τ.descend?.bind fun υ ↦
    (descendN n υ).bind fun (base, ts) ↦ some (base, τ :: ts)

/-- The starting painting is included exactly when it is nonempty.
The returned list is in descent order and excludes the empty base. -/
def descentChain? (τ : PBP) := descendN τ.depth τ

private theorem descendN_spec (n : ℕ) (τ base : PBP) (ts : List PBP) (hn : τ.depth = n) :
    descendN n τ = some (base, ts) ↔
      ts.length = n ∧ ts.headD base = τ ∧ IsDescentChain base ts := by
  induction n generalizing τ ts with
  | zero =>
    have he := τ.depth_zero.mp hn
    cases ts with
    | nil =>
      simp only [descendN, Option.some.injEq, Prod.mk.injEq, List.length_nil, List.headD_nil,
        IsDescentChain, and_true, true_and]
      exact ⟨fun h ↦ ⟨h.symm, h ▸ he⟩, fun h ↦ h.1.symm⟩
    | cons => simp [descendN]
  | succ n ih =>
    rw [descendN, Option.bind_eq_some_iff]
    constructor
    · rintro ⟨υ, hu, h⟩
      obtain ⟨⟨b, us⟩, hb, he⟩ := Option.bind_eq_some_iff.mp h
      change some (b, τ :: us) = some (base, ts) at he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
      have hd := (descend?_eq_some _ _).mp hu
      have hdep := hd.depth (by omega)
      obtain ⟨hl, he, hc⟩ := (ih υ us (by omega)).mp hb
      exact ⟨by rw [List.length_cons, hl], rfl, by rw [IsDescentChain, he]; exact ⟨hd,hc⟩⟩
    · rintro ⟨hl, he, hc⟩
      cases ts with
      | nil => simp at hl
      | cons t ts =>
        change t = τ at he
        subst t
        rw [List.length_cons] at hl
        rw [IsDescentChain] at hc
        have hd := hc.1.depth (by omega)
        refine ⟨_, (descend?_eq_some _ _).mpr hc.1, Option.bind_eq_some_iff.mpr ?_⟩
        exact ⟨(base, ts), (ih _ ts (by omega)).mpr ⟨by omega, rfl, hc.2⟩, rfl⟩

/-- Soundness and completeness for chains ending at the first empty painting. -/
theorem descentChain?_eq_some (τ base : PBP) (ts : List PBP) :
    τ.descentChain? = some (base, ts) ↔
      ts.length = τ.depth ∧ ts.headD base = τ ∧ IsDescentChain base ts :=
  descendN_spec _ _ _ _ rfl

/-- Compute the cycle of the extended PBP. The zero cycle is some [].
The option is eliminated in DescentTotal without a fallback value. -/
def computeAC (τ : PBP) (wp : PPSet) : Option ACResult :=
  τ.descentChain?.map fun (base, ts) ↦ paintedAC base.γ ts wp

theorem computeAC_spec (τ : PBP) (wp : PPSet) (ac : ACResult) :
    τ.computeAC wp = some ac ↔ ∃ base ts, ts.length = τ.depth ∧ ts.headD base = τ ∧
      IsDescentChain base ts ∧ paintedAC base.γ ts wp = ac := by
  simp only [computeAC, Option.map_eq_some_iff, Prod.exists, descentChain?_eq_some, and_assoc]

theorem computeAC_empty (τ : PBP) (wp : PPSet) (he : τ.P.shape = ⊥ ∧ τ.Q.shape = ⊥) :
    τ.computeAC wp = some (AC.base τ.γ) := by
  rw [computeAC, descentChain?, τ.depth_zero.mpr he]
  rfl

/-- Every term returned by the computation has the correct row constraints
and the signature read off from the original painting. -/
theorem computeAC_valid_sign {τ : PBP} {wp : PPSet} {ac : ACResult}
    (h : τ.computeAC wp = some ac) :
    ∀ r ∈ ac, ILS.ValidFor r.2 τ.γ ∧ ILS.sign r.2 = (↑τ.signature.1, ↑τ.signature.2) := by
  obtain ⟨base, ts, _, he, hc, rfl⟩ := (computeAC_spec _ _ _).mp h
  cases ts with
  | nil =>
    change base = τ at he
    subst base
    rw [IsDescentChain] at hc
    rw [paintedAC_nil]
    intro r hr
    refine ⟨AC.base_valid τ.γ r hr, ?_⟩
    have hs := AC.base_sign τ.γ r hr
    cases hγ : τ.γ <;>
      simpa [signature, hγ, PaintedYoungDiagram.countSym, hc.1, hc.2] using hs
  | cons t ts =>
    change t = τ at he
    subst t
    simpa only [gradingSignature_eq] using hc.valid_sign wp

/-- The executable recursion agrees with (11.2) on the descent of a
nonempty painting. A failed check in the remaining chain propagates. -/
theorem computeAC_step {τ υ : PBP} (hd : τ.IsDescent υ) (hn : τ.depth ≠ 0) (wp : PPSet) :
    τ.computeAC wp = (υ.computeAC (wp.descend τ.γ)).map fun ac ↦
      AC.step ac τ.γ τ.signature.1 τ.signature.2 τ.epsilon
        (if τ.γ = .C ∨ τ.γ = .M then wp.epsilon else 0) := by
  unfold computeAC descentChain?
  rw [← hd.depth hn, descendN, (descend?_eq_some _ _).mpr hd, Option.bind_some]
  cases descendN υ.depth υ with
  | none => rfl
  | some pair =>
    obtain ⟨base, ts⟩ := pair
    exact congrArg some (paintedAC_cons base.γ τ ts wp)

/-- The same relabeling applies to the automatically computed descent chain. -/
theorem computeAC_relabel {τ base : PBP} {ts : List PBP}
    (h : τ.descentChain? = some (base, ts)) (wp : PPSet) :
    τ.computeAC wp = some ((AC.foldPublished base.γ (toACChain ts wp)).relabel τ.γ) := by
  obtain ⟨_, he, hc⟩ := (descentChain?_eq_some _ _ _).mp h
  have ht : outerType base.γ ts = τ.γ := by rw [← he]; cases ts <;> rfl
  rw [computeAC, h, Option.map_some, ← ht]
  exact congrArg some (paintedAC_relabel hc.followsTypes wp)

section Examples

private def oneBox (x : DRCSymbol) : PaintedYoungDiagram :=
  .onShape (YoungDiagram.ofRowLens [1] (by unfold List.SortedGE; intro i j _; simp)) (fun _ _ ↦ x)

private def blank : PaintedYoungDiagram := .onShape ⊥ (fun _ _ ↦ .dot)

/-- Rank one, starting at the painting itself. The small orthogonal
space has signature (1,0) and the output has a negative length-two mark. -/
theorem computeAC_M_one :
    ((checkPaint .M (oneBox .s) blank).bind fun τ ↦ τ.computeAC ∅) =
      some [(1, [(0, 0), (-1, 0)])] := by decide +kernel

example : ((checkPaint .M (oneBox .s) blank).bind fun τ ↦ τ.computeAC {0}) =
    some [(1, [(0, 0), (1, 0)])] := by decide +kernel

example : ((checkPaint .M (oneBox .c) blank).bind fun τ ↦ τ.computeAC ∅) =
    some [(1, [(0, 0), (0, -1)])] := by decide +kernel

example : (checkPaint .M (oneBox .d) blank).isNone := by decide +kernel

end Examples
end PBP
