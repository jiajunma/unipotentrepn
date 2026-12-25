import CombUnipotent.MYD.PaintedChain
import CombUnipotent.MYD.CheckPaint

set_option backward.isDefEq.respectTransparency false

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

/-- The first-column inequalities used in the two orthogonal cases of §11.2. -/
def HasTail (τ : PBP) : Prop :=
  ((τ.γ = .Bplus ∨ τ.γ = .Bminus) ∧ τ.P.shape.colLen 0 ≤ τ.Q.shape.colLen 0) ∨
  (τ.γ = .D ∧ τ.Q.shape.colLen 0 < τ.P.shape.colLen 0)

theorem HasTail.nonempty {τ : PBP} (ht : HasTail τ) : τ.paperTailSymbols ≠ [] := by
  intro he
  have hn := congrArg List.length he
  rcases ht with ⟨hg,_⟩ | ⟨hg,hl⟩
  · rw [paperTailSymbols_length_B _ hg, List.length_nil] at hn
    omega
  · rw [paperTailSymbols_length_D _ hg, tailLen_D, List.length_nil] at hn
    omega

private theorem excessB_mem {τ : PBP} {x : DRCSymbol} :
    x ∈ τ.excessB ↔ ∃ i, τ.P.shape.colLen 0 ≤ i ∧ i < τ.Q.shape.colLen 0 ∧
      τ.Q.paint i 0 = x := by
  simp only [excessB, List.mem_map, List.mem_range, tailLen_B]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨_, Nat.le_add_right _ _, by omega, rfl⟩
  · rintro ⟨i, hi, hi', rfl⟩
    exact ⟨i - τ.P.shape.colLen 0, by omega, by rw [Nat.add_sub_of_le hi]⟩

private theorem excessD_mem {τ : PBP} {x : DRCSymbol} :
    x ∈ τ.excessD ↔ ∃ i, τ.Q.shape.colLen 0 ≤ i ∧ i < τ.P.shape.colLen 0 ∧
      τ.P.paint i 0 = x := by
  simp only [excessD, List.mem_map, List.mem_range, tailLen_D]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨_, Nat.le_add_right _ _, by omega, rfl⟩
  · rintro ⟨i, hi, hi', rfl⟩
    exact ⟨i - τ.Q.shape.colLen 0, by omega, by rw [Nat.add_sub_of_le hi]⟩

private theorem full_B {τ : PBP} (hg : τ.γ = .Bplus ∨ τ.γ = .Bminus) :
    τ.paperTailSymbols = τ.tailExtraB :: τ.excessB := by
  rcases hg with h|h <;> simp only [paperTailSymbols, h]

private theorem full_D_mem {τ : PBP} {x : DRCSymbol} (hg : τ.γ = .D)
    (hr : x ≠ .r) (hc : x ≠ .c) : x ∈ τ.paperTailSymbols ↔ x ∈ τ.excessD := by
  simp only [paperTailSymbols, hg]
  split
  · rename_i h
    rw [τ.excessD_correctD h]
    simp [hr, hc]
  · rfl

theorem paperTail_no_dot (τ : PBP) : .dot ∉ τ.paperTailSymbols := by
  have hb (h : τ.γ = .Bplus ∨ τ.γ = .Bminus) : .dot ∉ τ.paperTailSymbols := by
    rw [full_B h, List.mem_cons, excessB_mem]
    rintro (he | ⟨i, hi, hi', hp⟩)
    · unfold tailExtraB at he
      split_ifs at he <;> simp_all only [reduceCtorEq] <;> grind
    · exact (Nat.not_lt_of_le hi) (YoungDiagram.mem_iff_lt_colLen.mp
        ((τ.dot_match i 0).mpr ⟨YoungDiagram.mem_iff_lt_colLen.mpr hi', hp⟩).1)
  cases hg : τ.γ with
  | C | M => simp [paperTailSymbols, hg]
  | Bplus => exact hb (.inl hg)
  | Bminus => exact hb (.inr hg)
  | D =>
    rw [full_D_mem hg (by decide) (by decide), excessD_mem]
    rintro ⟨i, hi, hi', hp⟩
    exact (Nat.not_lt_of_le hi) (YoungDiagram.mem_iff_lt_colLen.mp
      ((τ.dot_match i 0).mp ⟨YoungDiagram.mem_iff_lt_colLen.mpr hi', hp⟩).1)

private theorem hasD_iff (P : PaintedYoungDiagram) :
    P.hasDInCol0 = true ↔ ∃ i, i < P.shape.colLen 0 ∧ P.paint i 0 = .d := by
  simp only [PaintedYoungDiagram.hasDInCol0, decide_eq_true_eq, Finset.Nonempty,
    Finset.mem_filter, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_colLen,
    Prod.exists]
  simp

private theorem d_mem_iff {τ : PBP} (ht : HasTail τ) :
    .d ∈ τ.paperTailSymbols ↔ τ.epsilon = 0 := by
  rcases ht with ⟨hg, hl⟩ | ⟨hg, hl⟩
  · have hn : τ.P.hasDInCol0 ≠ true := by
      rw [ne_eq, hasD_iff]
      rintro ⟨i, hi, he⟩
      have ha := τ.sym_P i 0 (YoungDiagram.mem_iff_lt_colLen.mpr hi)
      rcases hg with h|h <;> simp [h, he, DRCSymbol.allowed] at ha
    have hb : .d = τ.tailExtraB ↔
        0 < τ.P.shape.colLen 0 ∧ τ.Q.paint (τ.P.shape.colLen 0 - 1) 0 = .d := by
      unfold tailExtraB
      split_ifs <;> grind
    rw [full_B hg, List.mem_cons, excessB_mem, hb]
    simp only [epsilon, Bool.or_eq_true, hn, Bool.false_eq_true, false_or, hasD_iff, ite_eq_left_iff,
      one_ne_zero, imp_false, not_not]
    constructor
    · rintro (⟨hp,he⟩ | ⟨i,_,hi,he⟩)
      · exact ⟨_, by omega, he⟩
      · exact ⟨i,hi,he⟩
    · rintro ⟨i,hi,he⟩
      by_cases hm : τ.P.shape.colLen 0 ≤ i
      · exact .inr ⟨i,hm,hi,he⟩
      · have hm' := τ.mono_Q i 0 (τ.P.shape.colLen 0 - 1) 0 (by omega) le_rfl
          (YoungDiagram.mem_iff_lt_colLen.mpr (by omega))
        rw [he] at hm'
        left
        refine ⟨by omega, ?_⟩
        cases hx : τ.Q.paint (τ.P.shape.colLen 0 - 1) 0 <;> simp [hx, DRCSymbol.layerOrd] at hm' ⊢
  · rw [full_D_mem hg (by decide) (by decide), excessD_mem,
      PBPInstantiation.epsilon_zero_iff_tailSymbol_d τ hg hl, τ.tailSymbol_d_iff_d_in_col0 hg hl]
    constructor
    · rintro ⟨i,_,hi,he⟩
      exact ⟨i,hi,he⟩
    · rintro ⟨i,hi,he⟩
      refine ⟨i, ?_, hi, he⟩
      by_contra! h
      have hm := YoungDiagram.mem_iff_lt_colLen.mpr h
      have ha := τ.sym_Q i 0 hm
      simp only [hg, DRCSymbol.allowed] at ha
      have := ((τ.dot_match i 0).mpr ⟨hm,ha⟩).2
      simp [he] at this

/-- Lemma 11.3(a), including the extra B cell and the exceptional D cell. -/
theorem epsilon_zero_iff_paperTailSymbol_d {τ : PBP} (ht : HasTail τ) :
    τ.epsilon = 0 ↔ τ.paperTailSymbol = some .d := by
  rw [← d_mem_iff ht, paperTailSymbol]
  constructor
  · intro hm
    cases he : τ.paperTailSymbols.argmax DRCSymbol.layerOrd with
    | none => exact (ht.nonempty (List.argmax_eq_none.mp he)).elim
    | some x =>
      have hx := List.le_of_mem_argmax (f := DRCSymbol.layerOrd) (m := x) hm he
      cases x <;> simp_all [DRCSymbol.layerOrd]
  · exact fun h ↦ List.argmax_mem (f := DRCSymbol.layerOrd) h

private theorem fst_zero (τ : PBP) :
    τ.paperTailSignature.1 = 0 ↔ ∀ x ∈ τ.paperTailSymbols, x = .s := by
  have hn (l : List DRCSymbol) : 0 ≤ (l.map DRCSymbol.tailContrib).sum.1 := by
    induction l with
    | nil => exact le_rfl
    | cons x l ih =>
      rw [List.map_cons, List.sum_cons, Prod.fst_add]
      exact add_nonneg x.tailContrib_nonneg.1 ih
  unfold paperTailSignature
  induction τ.paperTailSymbols with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, Prod.fst_add, List.forall_mem_cons]
    rw [add_eq_zero_iff_of_nonneg x.tailContrib_nonneg.1 (hn xs)]
    exact and_congr x.tailContrib_fst_eq_zero_iff ih

/-- Lemma 11.3(b) for both types. -/
theorem paperTailSignature_fst_zero_iff {τ : PBP} (ht : HasTail τ) :
    τ.paperTailSignature.1 = 0 ↔ τ.paperTailSymbol = some .s := by
  rw [fst_zero, paperTailSymbol]
  constructor
  · intro hall
    cases he : τ.paperTailSymbols.argmax DRCSymbol.layerOrd with
    | none => exact (ht.nonempty (List.argmax_eq_none.mp he)).elim
    | some x => exact congrArg some (hall x (List.argmax_mem (f := DRCSymbol.layerOrd) he))
  · intro he x hx
    have hl := List.le_of_mem_argmax (f := DRCSymbol.layerOrd) (m := .s) hx he
    have hn := τ.paperTail_no_dot
    cases x <;> simp_all [DRCSymbol.layerOrd]

/-- The inequalities for the case split in the proof of Proposition 11.8.
When x = r, both q = 0 and q > 0 are possible. -/
theorem paperTail_bounds {τ : PBP} (ht : HasTail τ) {x : DRCSymbol}
    (he : τ.paperTailSymbol = some x) :
    let p := τ.paperTailSignature.1
    let q := τ.paperTailSignature.2
    match x with
    | .dot => False
    | .s => p = 0 ∧ 2 ≤ q ∧ τ.epsilon = 1
    | .r => 2 ≤ p ∧ 0 ≤ q ∧ τ.epsilon = 1
    | .c => 1 ≤ p ∧ 1 ≤ q ∧ τ.epsilon = 1
    | .d => 1 ≤ p ∧ 1 ≤ q ∧ τ.epsilon = 0 := by
  have hm : x ∈ τ.paperTailSymbols := List.argmax_mem (f := DRCSymbol.layerOrd) he
  have bound (l : List DRCSymbol) :
      0 ≤ (l.map DRCSymbol.tailContrib).sum.1 ∧ 0 ≤ (l.map DRCSymbol.tailContrib).sum.2 := by
    induction l with
    | nil => exact ⟨le_rfl, le_rfl⟩
    | cons y l ih =>
      rw [List.map_cons, List.sum_cons, Prod.fst_add, Prod.snd_add]
      exact ⟨add_nonneg y.tailContrib_nonneg.1 ih.1, add_nonneg y.tailContrib_nonneg.2 ih.2⟩
  have h : x.tailContrib.1 ≤ τ.paperTailSignature.1 ∧
      x.tailContrib.2 ≤ τ.paperTailSignature.2 := by
    obtain ⟨l,r,hl⟩ := List.append_of_mem hm
    have hl' := bound l
    have hr := bound r
    simp only [paperTailSignature, hl, List.map_append, List.map_cons, List.sum_append,
      List.sum_cons, Prod.fst_add, Prod.snd_add]
    omega
  have hε := epsilon_zero_iff_paperTailSymbol_d ht
  have hs := paperTailSignature_fst_zero_iff ht
  rw [he] at hε hs
  cases x with
  | dot => exact (τ.paperTail_no_dot hm).elim
  | s | r | c | d =>
    simp [DRCSymbol.tailContrib] at h hε hs ⊢; omega

end PBP
