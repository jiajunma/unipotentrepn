import CombUnipotent.MYD.PaintedChain
import CombUnipotent.MYD.CheckPaint

/-!
# Tail corrections on special shapes (BMSZ §11.2)

The old sums count the excess first-column cells. The paper adds a boundary
symbol in B and replaces one r by c in the exceptional case in D. These
operations affect (11.10) independently of the correction to (9.32).
-/

namespace PBP

/-- The additional B symbol. At a dot or s boundary the B label decides. -/
def tailExtraB (τ : PBP) : DRCSymbol :=
  let a := τ.P.shape.colLen 0
  let x := τ.Q.paint (a - 1) 0
  if a = 0 ∨ x = .dot ∨ x = .s then
    if τ.γ = .Bplus then .c else .s
  else x

private def excessB (τ : PBP) : List DRCSymbol :=
  (List.range τ.tailLen_B).map fun i ↦ τ.Q.paint (τ.P.shape.colLen 0 + i) 0

private def excessD (τ : PBP) : List DRCSymbol :=
  (List.range τ.tailLen_D).map fun i ↦ τ.P.paint (τ.Q.shape.colLen 0 + i) 0

/-- The multiset of symbols in (11.4), listed before rearranging in layer order.
For C/M and the empty D diagram the list is empty. -/
def paperTailSymbols (τ : PBP) : List DRCSymbol :=
  match τ.γ with
  | .Bplus | .Bminus => τ.tailExtraB :: τ.excessB
  | .D => if τ.correctD then .c :: τ.excessD.tail else τ.excessD
  | .C | .M => []

/-- The bottom symbol (11.5) is maximal in layer order, when the tail exists. -/
def paperTailSymbol (τ : PBP) : Option DRCSymbol :=
  τ.paperTailSymbols.argmax DRCSymbol.layerOrd

/-- Signature of the whole tail column in §11.2. -/
def paperTailSignature (τ : PBP) : ℤ × ℤ :=
  (τ.paperTailSymbols.map DRCSymbol.tailContrib).sum

/-- The corrected exponent (11.10), with the corrected B → M marking of (9.32). -/
def paperGammaTau (τ : PBP) : ℤ :=
  (τ.paperTailSignature.1 - τ.paperTailSignature.2) / 2

private theorem column_sum (f : ℕ → DRCSymbol) (n : ℕ) :
    (((List.range n).map f).map DRCSymbol.tailContrib).sum =
      (Finset.range n).fold (fun a b : ℤ × ℤ ↦ a + b) (0, 0) (fun i ↦ (f i).tailContrib) := by
  induction n with
  | zero => simp [Finset.fold]; rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_append, List.sum_append, ih,
      Finset.range_add_one, Finset.fold_insert (by simp), add_comm]
    simp only [List.map_singleton, List.sum_singleton]

/-- The D exception replaces the first entry of the excess column, which is r. -/
private theorem excessD_correctD (τ : PBP) (h : τ.correctD) :
    τ.excessD = .r :: τ.excessD.tail := by
  have hb : τ.P.shape.colLen 1 = τ.Q.shape.colLen 0 + 1 := h.1
  have hr := h.2.1
  rw [hb, Nat.add_sub_cancel] at hr
  have hlen : 0 < τ.tailLen_D := by
    have := τ.P.shape.colLen_anti 0 1 (by decide)
    unfold tailLen_D
    omega
  rw [excessD, show τ.tailLen_D = τ.tailLen_D - 1 + 1 from (Nat.sub_add_cancel hlen).symm,
    List.range_succ_eq_map, List.map_cons, Nat.add_zero, hr]
  rfl

/-- In type B the omitted boundary symbol contributes one additional cell. -/
theorem paperTailSignature_B (τ : PBP) (hγ : τ.γ = .Bplus ∨ τ.γ = .Bminus) :
    τ.paperTailSignature = τ.tailSignature_B + τ.tailExtraB.tailContrib := by
  have he : τ.paperTailSymbols = τ.tailExtraB :: τ.excessB := by
    rcases hγ with h | h <;> simp only [paperTailSymbols, h]
  rw [paperTailSignature, he, List.map_cons, List.sum_cons, excessB, column_sum, add_comm]
  rfl

/-- In type D the correction changes the signature by w(c) − w(r) = (−1,1). -/
theorem paperTailSignature_D (τ : PBP) (hγ : τ.γ = .D) :
    τ.paperTailSignature =
      if τ.correctD then τ.tailSignature_D + (-1, 1) else τ.tailSignature_D := by
  have hs : (τ.excessD.map DRCSymbol.tailContrib).sum = τ.tailSignature_D := by
    rw [excessD, column_sum]
    rfl
  simp only [paperTailSignature, paperTailSymbols, hγ]
  split
  · rename_i h
    rw [← hs, τ.excessD_correctD h]
    simp only [List.tail_cons, List.map_cons, List.sum_cons, DRCSymbol.tailContrib]
    ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> omega
  · exact hs

/-- The corrected B column has one more cell than the excess column. -/
theorem paperTailSymbols_length_B (τ : PBP) (hγ : τ.γ = .Bplus ∨ τ.γ = .Bminus) :
    τ.paperTailSymbols.length = τ.tailLen_B + 1 := by
  rcases hγ with h | h <;> simp [paperTailSymbols, h, excessB]

/-- The replacement in D preserves the length. -/
theorem paperTailSymbols_length_D (τ : PBP) (hγ : τ.γ = .D) :
    τ.paperTailSymbols.length = τ.tailLen_D := by
  have hlen : τ.excessD.length = τ.tailLen_D := by simp [excessD]
  simp only [paperTailSymbols, hγ]
  split
  · rename_i h
    rw [τ.excessD_correctD h] at hlen
    exact hlen
  · exact hlen

/-- Each tail cell contributes two in total, so (11.10) has integral exponent. -/
theorem paperTailSignature_sum (τ : PBP) :
    τ.paperTailSignature.1 + τ.paperTailSignature.2 = 2 * τ.paperTailSymbols.length := by
  unfold paperTailSignature
  induction τ.paperTailSymbols with
  | nil => rfl
  | cons x xs ih =>
    have hx := x.tailContrib_sum
    simp only [List.map_cons, List.sum_cons, Prod.fst_add, Prod.snd_add, List.length_cons]
    omega

/-- Vanishing of the second coordinate requires every entry to be r. -/
theorem paperTailSignature_snd_zero_iff (τ : PBP) :
    τ.paperTailSignature.2 = 0 ↔ ∀ x ∈ τ.paperTailSymbols, x = .r := by
  have hn (l : List DRCSymbol) : 0 ≤ (l.map DRCSymbol.tailContrib).sum.2 := by
    induction l with
    | nil => exact le_rfl
    | cons x l ih =>
      rw [List.map_cons, List.sum_cons, Prod.snd_add]
      exact add_nonneg x.tailContrib_nonneg.2 ih
  unfold paperTailSignature
  induction τ.paperTailSymbols with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, Prod.snd_add, List.forall_mem_cons]
    rw [add_eq_zero_iff_of_nonneg x.tailContrib_nonneg.2 (hn xs)]
    exact and_congr x.tailContrib_snd_eq_zero_iff ih

/-- The division by two in the corrected (11.10) is exact. -/
theorem paperGammaTau_twice (τ : PBP) :
    2 * τ.paperGammaTau = τ.paperTailSignature.1 - τ.paperTailSignature.2 := by
  have := τ.paperTailSignature_sum
  rw [paperGammaTau]
  omega

/-- The B correction shifts the exponent by 1 for r, by −1 for s and by zero for c or d. -/
theorem paperGammaTau_B (τ : PBP) (hγ : τ.γ = .Bplus ∨ τ.γ = .Bminus) :
    τ.paperGammaTau = τ.gammaTau +
      (τ.tailExtraB.tailContrib.1 - τ.tailExtraB.tailContrib.2) / 2 := by
  have hg : τ.gammaTau = (τ.tailSignature_B.1 - τ.tailSignature_B.2) / 2 := by
    rcases hγ with h | h <;> simp only [gammaTau, h]
  rw [paperGammaTau, τ.paperTailSignature_B hγ, Prod.fst_add, Prod.snd_add, hg]
  cases τ.tailExtraB <;> simp only [DRCSymbol.tailContrib] <;> omega

/-- In D the exceptional replacement decreases the exponent by one. -/
theorem paperGammaTau_D (τ : PBP) (hγ : τ.γ = .D) :
    τ.paperGammaTau = if τ.correctD then τ.gammaTau - 1 else τ.gammaTau := by
  rw [paperGammaTau, τ.paperTailSignature_D hγ]
  simp only [gammaTau, hγ]
  split <;> simp only [Prod.fst_add, Prod.snd_add]
  omega

/-- The two corrected B/M twists combine under the difference of (11.7) or (11.9). -/
theorem paperGammaTau_B_two_step (τ : PBP) (E : ILS) (p q u v : ℤ)
    (hodd : (u + v) % 2 = 1)
    (hsig : p - q = u - v + (τ.paperTailSignature.1 - τ.paperTailSignature.2)) :
    ILS.charTwistCM (ILS.charTwistCM E ((u - v + 1) / 2)) ((p - q + 1) / 2) =
      ILS.charTwistCM E τ.paperGammaTau :=
  ILS.charTwistCM_BM_MB E _ _ _ (by omega) hsig

/-- The D/C twists combine with the same tail exponent for even inner dimension. -/
theorem paperGammaTau_D_two_step (τ : PBP) (E : ILS) (p q u v : ℤ)
    (heven : (u + v) % 2 = 0)
    (hsig : p - q = u - v + (τ.paperTailSignature.1 - τ.paperTailSignature.2)) :
    ILS.charTwistCM (ILS.charTwistCM E ((u - v) / 2)) ((p - q) / 2) =
      ILS.charTwistCM E τ.paperGammaTau := by
  rw [← ILS.charTwistCM_add, paperGammaTau]
  apply ILS.charTwistCM_parity
  omega

section Examples

private def emptySide : PaintedYoungDiagram :=
  .onShape ⊥ (fun _ _ ↦ .dot)

private def oneRow (n : ℕ) (f : ℕ → DRCSymbol) : PaintedYoungDiagram :=
  .onShape (YoungDiagram.ofRowLens [n] (by unfold List.SortedGE; intro i j _; simp))
    (fun _ j ↦ f j)

/-- For the type D shape attached to (3,1), a column with s above r has q = 2.
Thus a bottom r alone does not imply q = 0. -/
theorem paperTail_sr :
    ∃ τ : PBP, τ.γ = .D ∧ τ.P.shape.colLens = [2] ∧ τ.Q.shape.colLens = [] ∧
      τ.paperTailSymbols = [.s, .r] ∧ τ.paperTailSymbol = some .r ∧
      τ.paperTailSignature = (2, 2) := by
  let μ := YoungDiagram.ofColLens [2] (by unfold List.SortedGE; intro i j _; simp)
  let P := PaintedYoungDiagram.onShape μ fun i _ ↦ if i = 0 then .s else .r
  let τ := ofLegal .D P emptySide (by decide +kernel)
  have hg : τ.γ = .D := rfl
  refine ⟨τ, hg, ?_, ?_, ?_⟩
  · exact YoungDiagram.colLens_ofColLens (by simp)
  · change (⊥ : YoungDiagram).colLens = []
    apply List.length_eq_zero_iff.mp
    rw [YoungDiagram.length_colLens, YoungDiagram.rowLen_eq_card]
    decide +kernel
  · simp only [paperTailSignature, paperTailSymbol, paperTailSymbols, hg, correctD,
      excessD, tailLen_D, YoungDiagram.colLen_eq_card]
    decide +kernel

/-- A B⁺ painting with one s on the right receives the additional c, which is last. -/
theorem paperTail_Bplus_s :
    ∃ τ : PBP, τ.γ = .Bplus ∧ τ.tailSignature_B = (0, 2) ∧
      τ.paperTailSymbol = some .c ∧ τ.paperTailSignature = (1, 3) := by
  let τ := ofLegal .Bplus emptySide (oneRow 1 fun _ ↦ .s) (by decide +kernel)
  have hg : τ.γ = .Bplus := rfl
  refine ⟨τ, hg, ?_⟩
  simp only [paperTailSignature, paperTailSymbol, paperTailSymbols, hg, tailExtraB,
    tailSignature_B, excessB, tailLen_B, YoungDiagram.colLen_eq_card]
  decide +kernel

/-- For the D painting with first row (r,c), the exceptional tail is the singleton c. -/
theorem paperTail_D_rc :
    ∃ τ : PBP, τ.γ = .D ∧ τ.correctD ∧ τ.tailSignature_D = (2, 0) ∧
      τ.paperTailSymbols = [.c] ∧ τ.paperTailSignature = (1, 1) := by
  let P := oneRow 2 fun j ↦ if j = 0 then .r else .c
  let τ := ofLegal .D P emptySide (by decide +kernel)
  have hg : τ.γ = .D := rfl
  refine ⟨τ, hg, ?_⟩
  simp only [paperTailSignature, paperTailSymbols, hg, correctD, tailSignature_D,
    excessD, tailLen_D, YoungDiagram.colLen_eq_card]
  decide +kernel

end Examples

end PBP
