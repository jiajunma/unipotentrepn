import CombUnipotent.CountingProof.Independence

/-!
# Fixed-signature indices in (8.15) and their computable counts

For the quaternionic types enumerate the half multiplicities rather than the
C* and D* paintings. This also covers a vanishing factor in a balanced pair.
-/

namespace Quaternionic
open BMSZ.Orbit (Signs)
open DualPart

variable {dp : DualPart} {p : Heights}

/-- The signature along the free rows in Proposition 11.18. -/
def splitSign (p : Heights) (r : Splits p.a p.b) : Signs :=
  (∑ i, (2 * p.a i + 2 * (r i).val),
   ∑ i, (2 * p.a i + 2 * (p.b i - (r i).val - p.a i)))

theorem splitSign_eq (hs : Separated p.a p.b) (t : CStar p.a p.b) :
    splitSign p (cycleC hs t) = t.sign := by
  apply Prod.ext
  · rfl
  · dsimp only [splitSign,CStar.sign,CStar.q]
    apply Finset.sum_congr rfl
    intro i _
    change 2 * p.a i + 2 * (p.b i - (p.b i - t.t i) - p.a i) = _
    have := t.hi i
    omega

def countC (dp : DualPart) (z : Signs) : ℕ :=
  let p := heights dp
  (Finset.univ.filter fun r : Splits p.a p.b ↦ splitSign p r = z).card

def countD (dp : DualPart) (z : Signs) : ℕ :=
  let p := heights dp.tail
  let n := leading dp + ∑ i, (p.a i + p.b i)
  if (n,n) = z then ∏ i, (p.b i + 1 - p.a i) else 0

theorem countC_eq (h : OrbitInput dp .C) (z : Signs) :
    Nat.card {t : ExtC dp // t.2.sign = z} = countC dp z := by
  let e := (reduceC h).trans (cycleC (input_C h).separated)
  have hs (t : ExtC dp) : t.2.sign = z ↔ splitSign (heights dp) (e t) = z := by
    rw [show e t = cycleC (input_C h).separated (reduceC h t) from rfl,splitSign_eq,reduceC_sign]
  rw [Nat.card_congr (e.subtypeEquiv (q := fun r ↦ splitSign (heights dp) r = z) hs),Nat.card_eq_fintype_card,Fintype.card_subtype]
  rfl

theorem countD_eq (h : OrbitInput dp .D) (z : Signs) :
    Nat.card {t : ExtD dp // t.2.signature = z} = countD dp z := by
  have hs (t : ExtD dp) : t.2.signature = z ↔ (reduceD h t).signature = z := by
    rw [reduceD_sign]
  rw [Nat.card_congr ((reduceD h).subtypeEquiv (q := fun t ↦ t.signature = z) hs),Nat.card_eq_fintype_card,Fintype.card_subtype]
  unfold DStar.signature countD
  dsimp only
  split
  · rename_i ht
    simp only [ht,Finset.filter_true]
    rw [Finset.card_univ,card_DStar (input_D h).tail.separated (input_D h).left]
  · rename_i ht
    simp [ht]

end Quaternionic

namespace DualPart
open SignatureCounts

abbrev FixedFamily (dp : DualPart) (γ : RootType) (u : Exponent) :=
  {t : Family dp γ // t.2.val.signature = u}

abbrev FixedSpecial (dp : DualPart) (γ : RootType) (u : Exponent) :=
  {t : Paintings dp γ ∅ // t.val.signature = u}

def fixedSplit {dp : DualPart} {γ : RootType} (u : Exponent) :
    {t : Extended dp γ // t.1.val.signature = u} ≃ FixedSpecial dp γ u × Selected dp γ where
  toFun t := (⟨t.val.1,t.property⟩,t.val.2)
  invFun t := ⟨(t.1.val,t.2),t.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_fixed_special (dp : DualPart) (γ : RootType) (u : Exponent) :
    Nat.card (FixedSpecial dp γ u) = coeff (signatureTerms dp γ ∅) u := by
  rw [signatureTerms_coeff,Nat.card_eq_fintype_card,Fintype.card_subtype]
  rfl

theorem card_fixed_family {dp : DualPart} {γ : RootType} (h : GoodParity dp γ) (u : Exponent) :
    Nat.card (FixedFamily dp γ u) = countGood dp γ u := by
  rw [Nat.card_congr ((fixedEquiv h u).trans (fixedSplit u)),Nat.card_prod,
    card_fixed_special,countGood_eq h,mul_comm]
  congr 1
  rw [Nat.card_eq_fintype_card,Fintype.card_coe,card_selections]

end DualPart

namespace BMSZ.Counting
open Analysis (Kind)
open DualPart Orbit Quaternionic SignatureCounts

/-- For the partition alone the two B labels agree. -/
def root : Kind → RootType
  | .B => .Bplus
  | .C | .Cstar => .C
  | .D | .Dstar => .D
  | .M => .M

/-- The disjoint union of all selected shapes in (8.15). -/
def FamilyAt (dp : DualPart) (s : Kind) (u : Signs) : Type :=
  match s with
  | .B => FixedFamily dp .Bplus u ⊕ FixedFamily dp .Bminus u
  | .Cstar => {t : ExtC dp // t.2.sign = u}
  | .Dstar => {t : ExtD dp // t.2.signature = u}
  | _ => FixedFamily dp (root s) u

/-- The single special shape at the specified real form, as in (2.19). -/
def SpecialAt (dp : DualPart) (s : Kind) (u : Signs) : Type :=
  match s with
  | .B => FixedSpecial dp .Bplus u ⊕ FixedSpecial dp .Bminus u
  | .Cstar => {t : paintC dp ∅ // t.sign = u}
  | .Dstar => {t : paintD dp ∅ // t.signature = u}
  | _ => FixedSpecial dp (root s) u

instance (dp : DualPart) (s : Kind) (u : Signs) : Finite (FamilyAt dp s u) := by
  cases s <;> unfold FamilyAt <;> dsimp only <;> infer_instance

instance (dp : DualPart) (s : Kind) (u : Signs) : Finite (SpecialAt dp s u) := by
  cases s <;> unfold SpecialAt <;> dsimp only <;> infer_instance

def decorations (dp : DualPart) (s : Kind) : ℕ :=
  if quaternionic s then 1 else 2 ^ (primitivePairs dp (root s)).card

def specialCount (dp : DualPart) (s : Kind) (u : Signs) : ℕ :=
  match s with
  | .B => coeff (termsB dp ∅) u
  | .Cstar => countC dp u
  | .Dstar => countD dp u
  | _ => coeff (signatureTerms dp (root s) ∅) u

/-- Computes the right hand side without enumerating any nonempty selection. -/
def goodCount (dp : DualPart) (s : Kind) (u : Signs) : ℕ :=
  decorations dp s * specialCount dp s u

variable {dp : DualPart} {s : Kind}

theorem card_special (h : OrbitInput dp (root s)) (u : Signs) :
    Nat.card (SpecialAt dp s u) = specialCount dp s u := by
  cases s with
  | B =>
    change Nat.card (_ ⊕ _) = coeff (termsB dp ∅) u
    rw [Nat.card_sum,card_fixed_special,card_fixed_special,termsB_coeff,
      signatureTerms_coeff,signatureTerms_coeff]
  | Cstar => exact (count_special_C h u).symm.trans (countC_eq h u)
  | Dstar => exact (count_special_D h u).symm.trans (countD_eq h u)
  | C | D | M => exact card_fixed_special dp _ u

theorem card_family (h : OrbitInput dp (root s)) (u : Signs) :
    Nat.card (FamilyAt dp s u) = goodCount dp s u := by
  cases s with
  | B =>
    have hb : GoodParity dp .Bplus := h.parity
    have hm : GoodParity dp .Bminus := hb
    change Nat.card (FixedFamily dp .Bplus u ⊕ FixedFamily dp .Bminus u) = _
    rw [Nat.card_sum,card_fixed_family hb,card_fixed_family hm]
    exact countGood_B hb u
  | Cstar =>
    change _ = 1 * countC dp u
    rw [one_mul]
    exact countC_eq h u
  | Dstar =>
    change _ = 1 * countD dp u
    rw [one_mul]
    exact countD_eq h u
  | C | D | M => exact (card_fixed_family h.parity u).trans (countGood_eq h.parity u)

/-- Theorem 2.27, with the counting input from Corollary 8.7 displayed. -/
theorem thm_2_27 {U : Type*} (h : OrbitInput dp (root s)) (u : Signs)
    (coherent : Nat.card U = Nat.card (FamilyAt dp s u)) :
    Nat.card U = decorations dp s * Nat.card (SpecialAt dp s u) := by
  rw [coherent,card_family h,card_special h,goodCount]

end BMSZ.Counting
