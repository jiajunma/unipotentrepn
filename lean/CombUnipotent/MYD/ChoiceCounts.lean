import CombUnipotent.MYD.ChoiceFixed

/-!
# Fibre counts for ordinary cycles at an ordered signature

Forgetting all marks retains the integer coefficients. At a fixed special painting
the primitive selections and allowed determinant bits have one common weak value.
The strong values are pairwise distinct. This holds on the original type of labels,
including the two summands of the B special paintings and the empty D exception.
-/

noncomputable section
namespace BMSZ.Construction.ChoiceCounts

open Analysis (Kind)
open DualPart Orbit Counting

variable {xs : DualPart} {s : Kind} {z : Signs}

abbrev Parameters (xs : DualPart) (s : Kind) := Markings xs s × Fin (twists xs s)

def factor (xs : DualPart) (s : Kind) : ℕ :=
  twists xs s * 2 ^ (primitivePairs xs (root s)).card

theorem card_parameters (xs : DualPart) (hr : quaternionic s = false) :
    Nat.card (Parameters xs s) = factor xs s := by
  have he : Nat.card (Markings xs s) = 2 ^ (primitivePairs xs (root s)).card := by
    have ha (γ : RootType) : Nat.card (Selected xs γ) =
        2 ^ (primitivePairs xs γ).card := by
      rw [Nat.card_eq_fintype_card,Fintype.card_coe,card_selections]
    cases s <;> first | exact ha _ | contradiction
  rw [Nat.card_prod,he,Nat.card_fin,mul_comm]
  rfl

theorem card_parameters_labels (h : OrbitInput xs (root s)) (hr : quaternionic s = false)
    (z : Signs) :
    Nat.card (Labels xs s z) = factor xs s * specialCount xs s z := by
  rw [card_labels h,goodCount,decorations,hr,factor,mul_assoc]
  rfl

def initial (xs : DualPart) (s : Kind) : Parameters xs s := by
  refine ⟨?_,⟨0,FixedAC.zero_lt_twists _ _⟩⟩
  have ha (γ : RootType) : Selected xs γ :=
    ⟨∅,Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  cases s <;> first | exact ha _ | exact ()

def pack (p : SpecialAt xs s z) (u : Parameters xs s) : Labels xs s z := ((p,u.1),u.2)

/-- The signed B label, where present, belongs to the base painting. -/
def painting (hr : quaternionic s = false) (p : SpecialAt xs s z) : PBP := by
  cases s with
  | B =>
    change FixedSpecial xs .Bplus z ⊕ FixedSpecial xs .Bminus z at p
    exact Sum.elim (fun t ↦ t.1.1) (fun t ↦ t.1.1) p
  | C | M | D => exact p.1.1
  | Cstar | Dstar => contradiction

theorem node_painting (h : OrbitInput xs (root s)) (hr : quaternionic s = false)
    (a : ExtendedAt xs s z) : (nodeEquiv h hr z a).val.t = painting hr a.1 := by
  obtain ⟨p,w⟩ := a
  cases s with
  | B =>
    change FixedSpecial xs .Bplus z ⊕ FixedSpecial xs .Bminus z at p
    cases p <;> rfl
  | C | M | D => rfl
  | Cstar | Dstar => contradiction

/-- The weak cycle is the image in the integral module of signed diagrams. -/
def weak (h : OrbitInput xs (root s)) (hr : quaternionic s = false)
    (z : Signs) (a : Labels xs s z) : SYD.Cycle :=
  MYD.forget (ordinaryCycle h hr z a)

def base (hr : quaternionic s = false) (z : Signs) (p : SpecialAt xs s z) : SYD.Cycle :=
  MYD.forget ((painting hr p).cycle ∅).realize

theorem weak_eq (h : OrbitInput xs (root s)) (hr : quaternionic s = false)
    (a : Labels xs s z) : weak h hr z a = base hr z a.1.1 := by
  let p := (nodeEquiv h hr z a.1).val
  let e := a.2.castLE (twists_le xs s)
  change MYD.forget (ACResult.realize ((p.t.cycle p.w).pre e)) = _
  rw [Choice.onList_cycle p.valid p.mem e,Choice.realize,← LinearMap.comp_apply,
    Choice.linear_forget,base,← node_painting h hr a.1]

abbrev Fibre {α β : Type*} (f : α → β) (b : β) := {a // f a = b}

/-- All labels over a single special painting, with their actual input types. -/
def fixedEquiv (p : SpecialAt xs s z) :
    {a : Labels xs s z // a.1.1 = p} ≃ Parameters xs s where
  toFun a := (a.val.1.2,a.val.2)
  invFun u := ⟨pack p u,rfl⟩
  left_inv := by rintro ⟨⟨⟨a,w⟩,e⟩,ha⟩; change a = p at ha; subst a; rfl
  right_inv _ := rfl

theorem fixed_card (hr : quaternionic s = false) (p : SpecialAt xs s z) :
    Nat.card {a : Labels xs s z // a.1.1 = p} =
      twists xs s * 2 ^ (primitivePairs xs (root s)).card :=
  (Nat.card_congr (fixedEquiv p)).trans (card_parameters xs hr)

/-- Weak fibres split canonically into special paintings and all decoration parameters. -/
def weakEquiv (h : OrbitInput xs (root s)) (hr : quaternionic s = false)
    (z : Signs) (c : SYD.Cycle) :
    Fibre (weak h hr z) c ≃ Fibre (base (xs := xs) hr z) c × Parameters xs s where
  toFun a := (⟨a.val.1.1,(weak_eq h hr a.val).symm.trans a.property⟩,a.val.1.2,a.val.2)
  invFun a := ⟨pack a.1.val a.2,(weak_eq h hr _).trans a.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem weak_card (h : OrbitInput xs (root s)) (hr : quaternionic s = false)
    (z : Signs) (c : SYD.Cycle) :
    Nat.card (Fibre (weak h hr z) c) =
      factor xs s * Nat.card (Fibre (base (xs := xs) hr z) c) := by
  rw [Nat.card_congr (weakEquiv h hr z c),Nat.card_prod,card_parameters xs hr,mul_comm]

theorem weak_dvd (h : OrbitInput xs (root s)) (hr : quaternionic s = false)
    (z : Signs) (c : SYD.Cycle) :
    twists xs s * 2 ^ (primitivePairs xs (root s)).card ∣
      Nat.card {a : Labels xs s z // MYD.forget (ordinaryCycle h hr z a) = c} :=
  ⟨_,weak_card h hr z c⟩

theorem factor_pos (xs : DualPart) (s : Kind) : 0 < factor xs s :=
  Nat.mul_pos (FixedAC.zero_lt_twists xs s) (by positivity)

theorem factor_one_iff (xs : DualPart) (s : Kind) :
    factor xs s = 1 ↔
      (s ≠ .B ∧ (s ≠ .D ∨ xs = [])) ∧ primitivePairs xs (root s) = ∅ := by
  have ht : twists xs s = 1 ↔ s ≠ .B ∧ (s ≠ .D ∨ xs = []) := by
    unfold twists
    split <;> simp_all only [ne_eq,not_and_or,not_or,not_not] <;> tauto
  rw [← ht,factor]
  by_cases hp : primitivePairs xs (root s) = ∅
  · simp [hp]
  · have hn := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hp)
    have he : 1 < 2 ^ (primitivePairs xs (root s)).card :=
      Nat.pow_lt_pow_right (by decide : 1 < 2) hn
    have hg := lt_of_lt_of_le he (Nat.le_mul_of_pos_left _ (FixedAC.zero_lt_twists xs s))
    simp [hp,hg.ne']

theorem labels_exist_iff (h : OrbitInput xs (root s)) (z : Signs) :
    Nonempty (Labels xs s z) ↔ 0 < specialCount xs s z := by
  rw [← card_special h z,Nat.card_pos_iff]
  exact ⟨fun ⟨a⟩ ↦ ⟨⟨a.1.1⟩,inferInstance⟩,fun ⟨⟨p⟩,_⟩ ↦ ⟨pack p (initial xs s)⟩⟩

theorem weak_injective_iff (h : OrbitInput xs (root s)) (hr : quaternionic s = false)
    (z : Signs) :
    Function.Injective (weak h hr z) ↔ Function.Injective (base (xs := xs) hr z) ∧
      (0 < specialCount xs s z → factor xs s = 1) := by
  constructor
  · intro hi
    constructor
    · intro p q he
      have hh : weak h hr z (pack p (initial xs s)) = weak h hr z (pack q (initial xs s)) := by
        rw [weak_eq,weak_eq]
        exact he
      exact congrArg (fun a : Labels xs s z ↦ a.1.1) (hi hh)
    · intro hn
      obtain ⟨a⟩ := (labels_exist_iff h z).mpr hn
      rw [← card_parameters xs hr,Nat.card_eq_one_iff_unique]
      refine ⟨⟨?_⟩,⟨initial xs s⟩⟩
      intro u v
      have hh : weak h hr z (pack a.1.1 u) = weak h hr z (pack a.1.1 v) := by
        rw [weak_eq,weak_eq]
        rfl
      exact congrArg (fun b : Labels xs s z ↦ (b.1.2,b.2)) (hi hh)
  · rintro ⟨hb,hf⟩ a b he
    rw [weak_eq,weak_eq] at he
    have hn := hf ((labels_exist_iff h z).mp ⟨a⟩)
    have hu := (Nat.card_eq_one_iff_unique.mp ((card_parameters xs hr).trans hn)).1
    obtain ⟨hw,ht⟩ := Prod.mk.inj (hu.elim (a.1.2,a.2) (b.1.2,b.2))
    exact Prod.ext (Prod.ext (hb he) hw) ht

theorem weak_not_injective (h : OrbitInput xs (root s)) (hr : quaternionic s = false)
    (z : Signs) (hn : Nonempty (Labels xs s z))
    (hm : 1 < twists xs s * 2 ^ (primitivePairs xs (root s)).card) :
    ¬Function.Injective (weak h hr z) :=
  fun hi ↦ hm.ne' (((weak_injective_iff h hr z).mp hi).2 ((labels_exist_iff h z).mp hn))

theorem weak_collision_iff (h : OrbitInput xs (root s)) (hr : quaternionic s = false)
    (z : Signs) :
    ¬Function.Injective (weak h hr z) ↔
      ¬Function.Injective (base (xs := xs) hr z) ∨ 0 < specialCount xs s z ∧ 1 < factor xs s := by
  rw [weak_injective_iff,not_and_or,not_imp]
  have hf := factor_pos xs s
  exact or_congr Iff.rfl (and_congr Iff.rfl (by omega))

private theorem node_eq (p q : AtKind xs s z) (e f : Fin (twists xs s))
    (ht : p.val.t = q.val.t)
    (hc : p.val.cycle (e.castLE (twists_le xs s)) = q.val.cycle (f.castLE (twists_le xs s))) :
    p = q ∧ e = f := by
  have hp := (FixedAC.allowed_iff p.property.1).mpr
    (show (e.castLE (twists_le xs s)).val < twists xs s from e.isLt)
  have hq := (FixedAC.allowed_iff q.property.1).mpr
    (show (f.castLE (twists_le xs s)).val < twists xs s from f.isLt)
  obtain ⟨⟨a,w,ha,hw⟩,hsa,hza⟩ := p
  obtain ⟨⟨b,v,hb,hv⟩,hsb,hzb⟩ := q
  change a = b at ht
  subst b
  obtain ⟨hh,hi⟩ := Prod.mk.inj ((Choice.equal_iff ha hw hv hp hq).mp hc)
  subst v
  exact ⟨rfl,Fin.ext (congrArg (@Fin.val 2) hi)⟩

theorem strong_same (h : OrbitInput xs (root s)) (hr : quaternionic s = false)
    {a b : Labels xs s z} (ht : a.1.1 = b.1.1)
    (hc : ordinaryCycle h hr z a = ordinaryCycle h hr z b) : a = b := by
  let u := nodeEquiv h hr z
  have he : (u a.1).val.t = (u b.1).val.t := by
    rw [show u = nodeEquiv h hr z from rfl,node_painting,node_painting,ht]
  obtain ⟨hx,hy⟩ := node_eq (u a.1) (u b.1) a.2 b.2 he hc
  exact Prod.ext (u.injective hx) hy

/-- A strong fibre injects into the special paintings at the same weak target. -/
def strongEmbedding (h : OrbitInput xs (root s)) (hr : quaternionic s = false)
    (z : Signs) (c : ILS.MarkedCycle) :
    Fibre (ordinaryCycle h hr z) c ↪ Fibre (base (xs := xs) hr z) (MYD.forget c) where
  toFun a := ⟨a.val.1.1,(weak_eq h hr a.val).symm.trans (congrArg MYD.forget a.property)⟩
  inj' := by
    intro a b he
    exact Subtype.ext (strong_same h hr (congrArg Subtype.val he)
      (a.property.trans b.property.symm))

theorem strong_card_le_base (h : OrbitInput xs (root s)) (hr : quaternionic s = false)
    (z : Signs) (c : ILS.MarkedCycle) :
    Nat.card (Fibre (ordinaryCycle h hr z) c) ≤
      Nat.card (Fibre (base (xs := xs) hr z) (MYD.forget c)) :=
  Nat.card_le_card_of_injective _ (strongEmbedding h hr z c).injective

theorem strong_card_le (h : OrbitInput xs (root s)) (hr : quaternionic s = false)
    (z : Signs) (c : ILS.MarkedCycle) :
    Nat.card (Fibre (ordinaryCycle h hr z) c) ≤ specialCount xs s z := by
  rw [← card_special h z]
  exact (strong_card_le_base h hr z c).trans
    (Nat.card_le_card_of_injective _ Subtype.val_injective)

theorem strong_mul_le_weak (h : OrbitInput xs (root s)) (hr : quaternionic s = false)
    (z : Signs) (c : ILS.MarkedCycle) :
    factor xs s * Nat.card (Fibre (ordinaryCycle h hr z) c) ≤
      Nat.card (Fibre (weak h hr z) (MYD.forget c)) := by
  rw [weak_card]
  exact Nat.mul_le_mul_left _ (strong_card_le_base h hr z c)

open scoped Classical in
/-- A fixed painting contributes one entire parameter set or no label to a weak fibre. -/
theorem fixed_weak_card (h : OrbitInput xs (root s)) (hr : quaternionic s = false)
    (p : SpecialAt xs s z) (c : SYD.Cycle) :
    Nat.card {a : Labels xs s z // a.1.1 = p ∧ weak h hr z a = c} =
      if base hr z p = c then factor xs s else 0 := by
  split
  · next he =>
    have u : {a : Labels xs s z // a.1.1 = p ∧ weak h hr z a = c} ≃
        {a : Labels xs s z // a.1.1 = p} :=
      Equiv.subtypeEquivRight fun a ↦ ⟨And.left, fun ha ↦ ⟨ha,by rw [weak_eq,ha,he]⟩⟩
    rw [Nat.card_congr u]
    exact fixed_card hr p
  · next hn =>
    have : IsEmpty {a : Labels xs s z // a.1.1 = p ∧ weak h hr z a = c} := by
      refine ⟨?_⟩
      rintro ⟨a,ha,hc⟩
      rw [weak_eq,ha] at hc
      exact hn hc
    simp

theorem strong_fixed_injective (h : OrbitInput xs (root s)) (hr : quaternionic s = false)
    (p : SpecialAt xs s z) :
    Function.Injective (fun u ↦ ordinaryCycle h hr z (pack p u)) := by
  intro u v he
  have hx : pack p u = pack p v := strong_same h hr rfl he
  exact congrArg (fun a : Labels xs s z ↦ (a.1.2,a.2)) hx

/-- All marked values at a fixed painting are distinct even as integral cycles. -/
theorem strong_fixed_card (h : OrbitInput xs (root s)) (hr : quaternionic s = false)
    (p : SpecialAt xs s z) :
    Nat.card (Set.range fun u ↦ ordinaryCycle h hr z (pack p u)) =
      twists xs s * 2 ^ (primitivePairs xs (root s)).card := by
  rw [Nat.card_range_of_injective (strong_fixed_injective h hr p)]
  exact card_parameters xs hr

end BMSZ.Construction.ChoiceCounts
