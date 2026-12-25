import CombUnipotent.MYD.Algorithm
import CombUnipotent.MYD.PairShift
import CombUnipotent.MYD.TailCorrection
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Signature distributions and the generating functions of [BMSZb, §10.6]

A finite list stores one exponent pair per monomial, retaining repetitions.
'diagram' counts are obtained directly from the certified enumeration.
The two-row polynomial recurrence is implemented separately, so its
specialization at (1,1) and its coefficient calculations can be checked
without assuming an identity of the signature distributions.
-/

namespace SignatureCounts

abbrev Exponent := ℕ × ℕ
abbrev Terms := List Exponent

/-- Coefficient of the specified monomial, including zero outside the support. -/
def coeff (l : Terms) (u : Exponent) : ℕ := l.count u

/-- Executable table with one positive entry per occurring signature. -/
def table (l : Terms) : List (Exponent × ℕ) := l.dedup.map fun u ↦ (u, coeff l u)

theorem mem_table (l : Terms) (u : Exponent) (k : ℕ) :
    (u, k) ∈ table l ↔ 0 < k ∧ coeff l u = k := by
  rw [table, List.mem_map]
  constructor
  · rintro ⟨v, h, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨List.count_pos_iff.mpr (List.mem_dedup.mp h), rfl⟩
  · rintro ⟨h, rfl⟩
    exact ⟨u, List.mem_dedup.mpr (List.count_pos_iff.mp h), rfl⟩

theorem nodup_table (l : Terms) : ((table l).map Prod.fst).Nodup := by
  simpa [table, Function.comp_def] using List.nodup_dedup l

private theorem coeff_decide (l : Terms) (u : Exponent) :
    coeff l u = @List.count Exponent instBEqOfDecidableEq u l := by
  rw [coeff, List.count_eq_countP, @List.count_eq_countP Exponent instBEqOfDecidableEq]
  congr 1
  funext v
  apply Bool.eq_iff_iff.mpr
  simp

theorem sum_coeff (l : Terms) : ∑ u ∈ l.toFinset, coeff l u = l.length := by
  refine Eq.trans ?_ (List.sum_toFinset_count_eq_length l)
  exact Finset.sum_congr rfl fun u _ ↦ coeff_decide l u

/-- Evaluation of the represented polynomial. -/
def evaluate {R : Type*} [CommSemiring R] (l : Terms) (x y : R) : R :=
  (l.map fun u ↦ x ^ u.1 * y ^ u.2).sum

theorem evaluate_coeff {R : Type*} [CommSemiring R] (l : Terms) (x y : R) :
    evaluate l x y = ∑ u ∈ l.toFinset, (coeff l u : R) * (x ^ u.1 * y ^ u.2) := by
  rw [evaluate, Finset.sum_list_map_count]
  exact Finset.sum_congr rfl fun u _ ↦ by rw [coeff_decide, nsmul_eq_mul]

theorem evaluate_one (l : Terms) : evaluate l (1 : ℕ) 1 = l.length := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    simp only [evaluate, List.map_cons, List.sum_cons, one_pow, one_mul,
      List.length_cons] at ih ⊢
    omega

end SignatureCounts

namespace DualPart

open SignatureCounts

/-- One exponent pair for each painting of the actual shapes (8.9). -/
def signatureTerms (dp : DualPart) (γ : RootType) (wp : PPSet) : Terms :=
  (atSelection dp γ wp).map PBP.signature

/-- Optional restriction by a predicate on paintings, for example a tail class. -/
def restrictedTerms (dp : DualPart) (γ : RootType) (wp : PPSet) (keep : PBP → Bool) :
    Terms :=
  ((atSelection dp γ wp).filter keep).map PBP.signature

theorem restrictedTerms_coeff (dp : DualPart) (γ : RootType) (wp : PPSet)
    (keep : PBP → Bool) (u : Exponent) :
    coeff (restrictedTerms dp γ wp keep) u =
      (Finset.univ.filter fun t : Paintings dp γ wp ↦
        t.val.signature = u ∧ keep t.val = true).card := by
  classical
  rw [coeff, restrictedTerms, List.count_eq_countP, List.countP_map, List.countP_filter,
    List.countP_eq_length_filter, ← List.toFinset_card_of_nodup
      ((nodup_atSelection dp γ wp).filter _),
    ← Finset.card_image_of_injective _ (Subtype.val_injective (p := fun τ : PBP ↦
      τ.γ = γ ∧ τ.P.shape = (shapes dp γ wp).1 ∧ τ.Q.shape = (shapes dp γ wp).2))]
  apply congrArg Finset.card
  ext τ
  simp only [List.mem_toFinset, List.mem_filter, mem_atSelection, Bool.and_eq_true,
    Function.comp_apply, beq_iff_eq, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · exact fun ⟨hs, h⟩ ↦ ⟨⟨τ, hs⟩, h, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t.property, ht⟩

/-- Coefficients compute (8.15), with the two B labels still separate. -/
theorem signatureTerms_coeff (dp : DualPart) (γ : RootType) (wp : PPSet) (u : Exponent) :
    coeff (signatureTerms dp γ wp) u = cardAtSignature dp γ wp u := by
  simpa [signatureTerms, restrictedTerms, cardAtSignature] using
    restrictedTerms_coeff dp γ wp (fun _ ↦ true) u

theorem signatureTerms_sum (dp : DualPart) (γ : RootType) (wp : PPSet) :
    ∑ u ∈ (signatureTerms dp γ wp).toFinset, cardAtSignature dp γ wp u =
      Fintype.card (Paintings dp γ wp) := by
  simp only [← signatureTerms_coeff, sum_coeff, signatureTerms, List.length_map]
  exact length_atSelection dp γ wp

/-- C and M distributions are supported on one diagonal signature. -/
theorem signatureTerms_CM {dp : DualPart} {γ : RootType} {wp : PPSet}
    (hc : γ = .C ∨ γ = .M) (hg : GoodParity dp γ) (hw : wp ∈ selections dp γ)
    (u : Exponent) :
    coeff (signatureTerms dp γ wp) u =
      if (specialSize dp γ, specialSize dp γ) = u then Fintype.card (Paintings dp γ wp)
      else 0 := by
  rw [signatureTerms_coeff, cardAtSignature_CM hc hg hw]

/-- Sum over all markings on their own shapes, as in §10.1. -/
def familyTerms (dp : DualPart) (γ : RootType) : Terms :=
  (family dp γ).map (fun z ↦ z.1.signature)

theorem familyTerms_coeff (dp : DualPart) (γ : RootType) (u : Exponent) :
    coeff (familyTerms dp γ) u =
      ∑ wp ∈ selections dp γ, cardAtSignature dp γ wp u := by
  rw [familyTerms, family, List.map_flatMap, coeff, List.count_flatMap,
    ← toFinset_selectionList, List.sum_toFinset _ (nodup_selectionList dp γ)]
  simp only [List.map_map, Function.comp_def, ← signatureTerms_coeff, signatureTerms, coeff]

/-- In the extended list the fixed shape is repeated for every marking. -/
theorem extendedTerms_coeff (dp : DualPart) (γ : RootType) (u : Exponent) :
    coeff ((extended dp γ).map fun z ↦ z.1.signature) u =
      cardAtSignature dp γ ∅ u * 2 ^ (primitivePairs dp γ).card := by
  rw [extended, ← signatureTerms_coeff, ← length_selectionList, signatureTerms, coeff, coeff]
  generalize atSelection dp γ ∅ = l
  induction l with
  | nil => simp
  | cons τ l ih =>
    rw [List.product_cons, List.map_append, List.count_append, ih, List.map_map]
    simp only [Function.comp_def, List.map_const', List.count_replicate,
      List.map_cons, List.count_cons, add_mul]
    split <;> simp [add_comm]

end DualPart


namespace SignatureCounts

/-- A polynomial in each of the three tail classes of §10.6. -/
structure Triple where
  d : Terms
  cr : Terms
  s : Terms
  deriving DecidableEq, Repr

def Triple.all (f : Triple) : Terms := f.d ++ f.cr ++ f.s

def Triple.mass (f : Triple) : ℕ × ℕ × ℕ := (f.d.length, f.cr.length, f.s.length)

theorem Triple.length_all (f : Triple) : f.all.length = tripleSum f.mass := by
  simp [Triple.all, Triple.mass, tripleSum, add_assoc]

def Triple.get (f : Triple) : TailClass → Terms
  | .DD => f.d
  | .RC => f.cr
  | .SS => f.s

/-- Class from the final symbol of (10.7). The empty D case contributes to d. -/
def tailClass (τ : PBP) : TailClass :=
  match τ.paperTailSymbol with
  | none | some .d => .DD
  | some .r | some .c => .RC
  | some .s | some .dot => .SS

/-- Split the enumeration using the full tail, including the boundary symbol. -/
def classify (l : List PBP) : Triple :=
  let part := fun k ↦ (l.filter (fun τ ↦ tailClass τ = k)).map PBP.signature
  ⟨part .DD, part .RC, part .SS⟩

theorem classify_get (l : List PBP) (k : TailClass) :
    (classify l).get k = (l.filter (fun τ ↦ tailClass τ = k)).map PBP.signature := by
  cases k <;> rfl

theorem coeff_classify (l : List PBP) (u : Exponent) :
    coeff (classify l).all u = coeff (l.map PBP.signature) u := by
  induction l with
  | nil => rfl
  | cons τ l ih =>
    cases h : tailClass τ <;>
      simp [classify, Triple.all, coeff, List.count_cons, h] at ih ⊢ <;> omega

/-- Multiplication by one monomial. -/
def shift (u : Exponent) (l : Terms) : Terms :=
  l.map (fun v ↦ (u.1 + v.1, u.2 + v.2))

/-- Product of polynomials with a common shift in both coordinates. -/
def product (z : ℕ) (l r : Terms) : Terms :=
  l.flatMap fun v ↦ shift (z + v.1, z + v.2) r

theorem length_product (z : ℕ) (l r : Terms) :
    (product z l r).length = l.length * r.length := by
  induction l with
  | nil => simp [product]
  | cons t l ih =>
    simp only [product, List.flatMap_cons, List.length_append, shift,
      List.length_map, List.length_cons, Nat.succ_mul] at ih ⊢
    omega

/-- The coefficient after a shift is zero if the requested exponent is too small. -/
theorem coeff_shift (u v : Exponent) (l : Terms) :
    coeff (shift v l) u =
      if v.1 ≤ u.1 ∧ v.2 ≤ u.2 then coeff l (u.1 - v.1, u.2 - v.2) else 0 := by
  split
  · rename_i h
    have he : (v.1 + (u.1 - v.1), v.2 + (u.2 - v.2)) = u := Prod.ext
      (Nat.add_sub_of_le h.1) (Nat.add_sub_of_le h.2)
    have hi : Function.Injective (fun t : Exponent ↦ (v.1 + t.1, v.2 + t.2)) :=
      fun _ _ ha ↦ Prod.ext (Nat.add_left_cancel (Prod.mk.inj ha).1)
        (Nat.add_left_cancel (Prod.mk.inj ha).2)
    exact (congrArg (coeff (shift v l)) he.symm).trans
      (List.count_map_of_injective l _ hi (u.1 - v.1, u.2 - v.2))
  · rename_i h
    apply List.count_eq_zero.mpr
    rintro hm
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hm
    exact h ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩

/-- Convolution, with multiplicities and the two lower-bound guards. -/
theorem coeff_product (z : ℕ) (l r : Terms) (u : Exponent) :
    coeff (product z l r) u = ∑ v ∈ l.toFinset, coeff l v *
      (if z + v.1 ≤ u.1 ∧ z + v.2 ≤ u.2 then
        coeff r (u.1 - (z + v.1), u.2 - (z + v.2)) else 0) := by
  rw [product, coeff, List.count_flatMap, Finset.sum_list_map_count]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  change _ • coeff (shift (z + v.1, z + v.2) r) u = _
  rw [coeff_shift, coeff_decide l, smul_eq_mul]

theorem evaluate_product {R : Type*} [CommSemiring R] (z : ℕ) (l r : Terms) (x y : R) :
    evaluate (product z l r) x y = (x * y) ^ z * evaluate l x y * evaluate r x y := by
  induction l with
  | nil => simp [product, evaluate]
  | cons v l ih =>
    have he : evaluate (shift (z + v.1, z + v.2) r) x y =
        (x * y) ^ z * (x ^ v.1 * y ^ v.2) * evaluate r x y := by
      rw [evaluate, shift, List.map_map, evaluate, ← List.sum_map_mul_left]
      congr 1
      apply List.map_congr_left
      intro w _
      simp only [Function.comp_apply, pow_add, mul_pow, mul_assoc, mul_left_comm]
    change evaluate (shift (z + v.1, z + v.2) r ++ product z l r) x y = _
    simp only [evaluate, List.map_append, List.sum_append, List.map_cons, List.sum_cons] at he ih ⊢
    rw [he, ih, mul_add, add_mul]

end SignatureCounts

namespace DualPart

open SignatureCounts

/-- The B polynomial includes both labels, although their signatures differ. -/
def termsB (dp : DualPart) (wp : PPSet) : Terms :=
  signatureTerms dp .Bplus wp ++ signatureTerms dp .Bminus wp

theorem termsB_coeff (dp : DualPart) (wp : PPSet) (u : Exponent) :
    coeff (termsB dp wp) u =
      cardAtSignature dp .Bplus wp u + cardAtSignature dp .Bminus wp u := by
  rw [termsB, coeff, List.count_append, ← signatureTerms_coeff, ← signatureTerms_coeff]
  rfl

/-- Tail-refined coefficients of the direct enumeration. -/
theorem tail_coeff (dp : DualPart) (γ : RootType) (wp : PPSet) (k : TailClass)
    (u : Exponent) :
    coeff ((classify (atSelection dp γ wp)).get k) u =
      (Finset.univ.filter fun t : Paintings dp γ wp ↦
        t.val.signature = u ∧ tailClass t.val = k).card := by
  rw [classify_get]
  simpa [restrictedTerms] using
    restrictedTerms_coeff dp γ wp (fun τ ↦ decide (tailClass τ = k)) u

end DualPart

namespace SignatureCounts

/-- The n monomials of ν_{n−1}, including ν_{−1} = 0. -/
def nuTerms (n : ℕ) : Terms :=
  (List.range n).map (fun i ↦ (2 * i, 2 * (n - 1 - i)))

/-- The three D-tail polynomials for the rows (2k−1,1), k ≥ 1. -/
def tailD (k : ℕ) : Triple :=
  ⟨shift (1, 1) (nuTerms k) ++ shift (2, 2) (nuTerms (k - 1)),
   shift (2, 0) (nuTerms k) ++ shift (1, 1) (nuTerms k),
   [(0, 2 * k)]⟩

/-- The h polynomials of §10.6 when the inner tail ends in c or r. -/
def blocked (k : ℕ) : Triple :=
  ⟨shift (2, 2) (nuTerms (k - 1)) ++ shift (1, 3) (nuTerms (k - 1)),
   shift (1, 1) (nuTerms k) ++ shift (2, 2) (nuTerms (k - 1)),
   [(0, 2 * k)]⟩

/-- The two B labels together, for a single row 2k, including k = 0. -/
def singleB (k : ℕ) : Triple :=
  ⟨shift (2, 1) (nuTerms k) ++ shift (1, 2) (nuTerms k),
   shift (1, 0) (nuTerms (k + 1)) ++ shift (2, 1) (nuTerms k),
   [(0, 2 * k + 1)]⟩

theorem tailD_mass (k : ℕ) (hk : 0 < k) : (tailD k).mass = (tailCoeffs k).1 := by
  simp [tailD, Triple.mass, shift, nuTerms, tailCoeffs, nu]
  split_ifs <;> omega

theorem blocked_mass (k : ℕ) (hk : 0 < k) : (blocked k).mass = (tailCoeffs k).2 := by
  simp [blocked, Triple.mass, shift, nuTerms, tailCoeffs, nu]
  split_ifs <;> omega

theorem singleB_mass (r : ℕ) : (singleB (r / 2)).mass = countPBP_B [r] := by
  simp [singleB, Triple.mass, shift, nuTerms, countPBP_B, nu]
  split_ifs <;> omega

/-- The two branches of Proposition 10.11, with the shift exposed as an argument.
Use the strict drop r₂ > r₃ in the first branch, including a final D pair. -/
def step (k z : ℕ) (strict : Bool) (f : Triple) : Triple :=
  let part := fun c ↦
    if strict then product z ((tailD k).get c) f.all
    else product z ((tailD k).get c) f.d ++ product z ((blocked k).get c) f.cr
  ⟨part .DD, part .RC, part .SS⟩

theorem step_get (k z : ℕ) (strict : Bool) (f : Triple) (c : TailClass) :
    (step k z strict f).get c =
      if strict then product z ((tailD k).get c) f.all
      else product z ((tailD k).get c) f.d ++ product z ((blocked k).get c) f.cr := by
  cases c <;> rfl

theorem step_mass (k z : ℕ) (hk : 0 < k) (strict : Bool) (f : Triple) :
    (step k z strict f).mass =
      let ((d, cr, s), (d', cr', s')) := tailCoeffs k
      let (x, y, w) := f.mass
      if strict then ((x + y + w) * d, (x + y + w) * cr, (x + y + w) * s)
      else (x * d + y * d', x * cr + y * cr', x * s + y * s') := by
  have he : tailCoeffs k = ((tailD k).mass, (blocked k).mass) := by
    rw [tailD_mass k hk, blocked_mass k hk]
  rw [he]
  cases strict <;>
    simp [step, Triple.mass, Triple.get, length_product, Triple.length_all,
      tripleSum, mul_comm]

/-- Necessary exponent of (xy). The tail has degree 2k, while restoring
the first two rows increases total degree by r₁ + r₂. -/
theorem degree_shift (r₁ r₂ z : ℕ) (h : r₂ ≤ r₁) (hp : 0 < r₂)
    (he : (r₁ - r₂) % 2 = 0) :
    2 * z + 2 * ((r₁ - r₂) / 2 + 1) = r₁ + r₂ ↔ z = r₂ - 1 := by
  omega

/-- Two-row recursion with the shift forced by total degree. -/
def recurse (isB : Bool) : DualPart → Triple
  | [] => if isB then singleB 0 else ⟨[(0, 0)], [], []⟩
  | [r] => if isB then singleB (r / 2) else tailD (r / 2 + 1)
  | x :: y :: rest =>
    step ((x - y) / 2 + 1) (y - 1) (decide (y > rest.head?.getD 0)) (recurse isB rest)

/-- At (1,1) all three entries coincide with the existing D recursion. -/
theorem recurse_D_mass (dp : DualPart) : (recurse false dp).mass = countPBP_D dp := by
  match dp with
  | [] => rfl
  | [r] =>
    rw [recurse]
    exact (tailD_mass _ (Nat.succ_pos _)).trans (by simp [countPBP_D])
  | x :: y :: rest =>
    rw [recurse, step_mass _ _ (Nat.succ_pos _), recurse_D_mass rest]
    simp [countPBP_D]

/-- At (1,1) all three entries coincide with the existing B recursion. -/
theorem recurse_B_mass (dp : DualPart) : (recurse true dp).mass = countPBP_B dp := by
  match dp with
  | [] => rfl
  | [r] => exact singleB_mass r
  | x :: y :: rest =>
    rw [recurse, step_mass _ _ (Nat.succ_pos _), recurse_B_mass rest]
    simp [countPBP_B]

end SignatureCounts

namespace SignatureCounts

/-- The evaluation at (1,1) on the descended diagram in Proposition 10.12.
When the two leading rows agree the s class is excluded. -/
def readCM (strict : Bool) (f : Triple) : ℕ :=
  evaluate (if strict then f.all else f.d ++ f.cr) 1 1

theorem readCM_mass (strict : Bool) (f : Triple) :
    readCM strict f =
      if strict then tripleSum f.mass else f.mass.1 + f.mass.2.1 := by
  rw [readCM, evaluate_one]
  cases strict <;> simp [Triple.mass, Triple.all, tripleSum, add_assoc]

/-- A singleton C row has just one descended empty D painting. -/
def countsCM (isM : Bool) : DualPart → ℕ
  | [] => if isM then 1 else 0
  | [_] => readCM isM (recurse isM [])
  | x :: y :: rs => readCM (decide (x > y)) (recurse isM (y :: rs))

theorem countsCM_C (dp : DualPart) : countsCM false dp = countPBP_C dp := by
  match dp with
  | [] => rfl
  | [_] => rfl
  | x :: y :: rs =>
    rw [countsCM, readCM_mass, recurse_D_mass]
    simp [countPBP_C, tripleSum]

theorem countsCM_M {dp : DualPart} (hp : ∀ x ∈ dp, 0 < x) :
    countsCM true dp = countPBP_M dp := by
  have he : dp.filter (· > 0) = dp := List.filter_eq_self.mpr (by simpa using hp)
  rw [countPBP_M, he]
  match dp with
  | [] => rfl
  | [_] => rfl
  | x :: y :: rs =>
    rw [countsCM, readCM_mass, recurse_B_mass]
    simp [tripleSum]

end SignatureCounts

namespace DualPart
open SignatureCounts

/-- B specialization, with the enumeration and the polynomial recursion compared
at (1,1) on the special shapes. -/
theorem recurse_B_total (dp : DualPart) (hs : dp.SortedGE)
    (he : ∀ x ∈ dp, Even x) (hp : ∀ x ∈ dp, 0 < x) :
    evaluate (termsB dp ∅) (1 : ℕ) 1 = evaluate (recurse true dp).all (1 : ℕ) 1 := by
  rw [evaluate_one, evaluate_one, Triple.length_all, recurse_B_mass,
    termsB, List.length_append]
  simp only [signatureTerms, List.length_map, length_atSelection]
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 ^ (primitivePairs dp .Bplus).card by
    exact pow_pos (by decide) _)
  rw [add_mul, ← length_computeAll_B dp hs he hp, length_computeAll, length_computeAll]
  rfl

/-- D specialization at (1,1) on the special shapes. -/
theorem recurse_D_total (dp : DualPart) (hs : dp.SortedGE) (ho : ∀ x ∈ dp, Odd x) :
    evaluate (signatureTerms dp .D ∅) (1 : ℕ) 1 =
      evaluate (recurse false dp).all (1 : ℕ) 1 := by
  rw [evaluate_one, evaluate_one, Triple.length_all, recurse_D_mass,
    signatureTerms, List.length_map, length_atSelection]
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 ^ (primitivePairs dp .D).card by
    exact pow_pos (by decide) _)
  rw [← length_computeAll_D dp hs ho, length_computeAll]

/-- Signature-counting rule for C with either choice at the first pair and
all later pairs unselected. -/
theorem countsCM_C_coeff {dp : DualPart} {wp : PPSet} (hs : dp.SortedGE)
    (ho : ∀ x ∈ dp, Odd x) (hne : dp ≠ []) (hw : wp ∈ selections dp .C)
    (hf : wp ⊆ {0}) (u : Exponent) :
    coeff (signatureTerms dp .C wp) u =
      if (specialSize dp .C, specialSize dp .C) = u then countsCM false dp else 0 := by
  have hg : GoodParity dp .C := fun x hx _ ↦ Nat.odd_iff.mp (ho x hx)
  have h₀ : wp.erase 0 = ∅ := by
    ext i
    exact iff_of_false (fun hi ↦ (Finset.mem_erase.mp hi).1
      (Finset.mem_singleton.mp (hf (Finset.mem_erase.mp hi).2))) (Finset.notMem_empty _)
  have hc : Fintype.card (Paintings dp .C ∅) = countPBP_C dp := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 ^ (primitivePairs dp .C).card by
      exact pow_pos (by decide) _)
    rw [← length_computeAll_C dp hs ho hne, length_computeAll]
  rw [signatureTerms_CM (.inl rfl) hg hw, card_erase_zero_C hg hw, h₀, hc, countsCM_C]

/-- Signature-counting rule for M for every primitive-pair selection. -/
theorem countsCM_M_coeff {dp : DualPart} {wp : PPSet} (hs : dp.SortedGE)
    (he : ∀ x ∈ dp, Even x) (hp : ∀ x ∈ dp, 0 < x) (hw : wp ∈ selections dp .M)
    (u : Exponent) :
    coeff (signatureTerms dp .M wp) u =
      if (specialSize dp .M, specialSize dp .M) = u then countsCM true dp else 0 := by
  have hg : GoodParity dp .M := fun x hx _ ↦ Nat.even_iff.mp (he x hx)
  have hc : Fintype.card (Paintings dp .M ∅) = countPBP_M dp := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 ^ (primitivePairs dp .M).card by
      exact pow_pos (by decide) _)
    rw [← length_computeAll_M dp hs he hp, length_computeAll]
  rw [signatureTerms_CM (.inr rfl) hg hw, card_paintings_M, hc, countsCM_M hp]

end DualPart

namespace SignatureCounts

open DualPart

/-- A completely finite test for the desired identity of all coefficients. -/
def agrees (l r : Terms) : Bool := l.isPerm r

theorem agrees_iff (l r : Terms) :
    agrees l r = true ↔ ∀ u, coeff l u = coeff r u := by
  rw [agrees, List.isPerm_iff, List.perm_iff_count]
  rfl

/-- The printed (10.11)(a) with c₁ of the dual input gives z = 2 for [2,2].
The x⁴y coefficient is present in the paintings and absent in that formula. -/
theorem printed_B_22 :
    coeff (termsB [2, 2] ∅) (4, 1) = 1 ∧
      coeff (step 1 2 true (singleB 0)).all (4, 1) = 0 := by
  simp only [termsB, signatureTerms, atSelection, shapes, regular,
    List.mergeSort_eq_insertionSort]
  decide +kernel

/-- The printed (10.11)(b) gives z = 1 for [1,1]. Its right hand side
has no x² term. The empty D input is the constant polynomial in the d class. -/
theorem printed_D_11 :
    coeff (signatureTerms [1, 1] .D ∅) (2, 0) = 1 ∧
      coeff (step 1 1 false (recurse false [])).all (2, 0) = 0 := by
  simp only [signatureTerms, atSelection, shapes, regular, List.mergeSort_eq_insertionSort]
  decide +kernel

/-- With the degree shift, every coefficient agrees for the terminal D pair. -/
theorem corrected_D_11 :
    ∀ u, coeff (signatureTerms [1, 1] .D ∅) u = coeff (recurse false [1, 1]).all u := by
  apply (agrees_iff _ _).mp
  simp only [signatureTerms, atSelection, shapes, regular, List.mergeSort_eq_insertionSort]
  decide +kernel

/-- Both choices of the primitive pair give the same corrected polynomial. -/
theorem corrected_B_22 (wp : PPSet) (h : wp = ∅ ∨ wp = {0}) :
    ∀ u, coeff (termsB [2, 2] wp) u = coeff (recurse true [2, 2]).all u := by
  apply (agrees_iff _ _).mp
  rcases h with rfl | rfl <;>
    simp only [termsB, signatureTerms, atSelection, shapes, regular,
      List.mergeSort_eq_insertionSort] <;>
    decide +kernel

end SignatureCounts

namespace DualPart

open SignatureCounts

private theorem sum_cols (μ : YoungDiagram) : μ.colLens.sum = μ.cells.card := by
  have h : μ.colLens = (List.range (μ.rowLen 0)).map μ.colLen := by
    simp only [YoungDiagram.colLens, YoungDiagram.rowLens, YoungDiagram.colLen_transpose,
      show μ.transpose.rowLen = μ.colLen from funext μ.rowLen_transpose]
  rw [h, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  simp only [YoungDiagram.colLen_eq_card, YoungDiagram.col]
  symm
  apply Finset.card_eq_sum_card_fiberwise (f := Prod.snd)
  intro cell hc
  exact Finset.mem_range.mpr ((YoungDiagram.mem_iff_lt_rowLen.mp hc).trans_le
    (μ.rowLen_anti 0 cell.1 (Nat.zero_le _)))

/-- Degree read directly from the special columns, including the extra B sign. -/
def specialDegree (dp : DualPart) (γ : RootType) : ℕ :=
  let cols := specialColumns dp γ
  2 * (cols.1.sum + cols.2.sum) + if γ = .Bplus ∨ γ = .Bminus then 1 else 0

/-- Every monomial in the enumeration has the predicted degree. -/
theorem degree_signatureTerms {dp : DualPart} {γ : RootType} (hs : dp.SortedGE)
    (hp : ∀ x ∈ dp, 0 < x) (hg : GoodParity dp γ)
    {u : Exponent} (hu : u ∈ signatureTerms dp γ ∅) :
    u.1 + u.2 = specialDegree dp γ := by
  obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hu
  obtain ⟨rfl, hl, hr⟩ := (mem_atSelection _ _ _ _).mp hτ
  rw [specialDegree, ← columnLists_empty dp τ.γ hs hp hg, ← shapes_colLens,
    ← hl, ← hr, sum_cols, sum_cols, τ.P.card_eq_sum_countSym, τ.Q.card_eq_sum_countSym]
  cases he : τ.γ <;> simp [PBP.signature, he] <;> omega

/-- Restoring the first two rows adds their lengths to the degree. -/
theorem degree_two_rows (x y : ℕ) (rs : DualPart) {γ : RootType}
    (hb : γ = .Bplus ∨ γ = .Bminus ∨ γ = .D)
    (hx : x % 2 = (oddRows γ).toNat) (hy : y % 2 = (oddRows γ).toNat) :
    specialDegree (x :: y :: rs) γ = specialDegree rs γ + x + y := by
  rcases hb with rfl | rfl | rfl <;>
    simp [oddRows, specialDegree, specialColumns, dpartColLensP_B, dpartColLensQ_B,
      dpartColLensP_D, dpartColLensQ_D] at hx hy ⊢
  · omega
  · omega
  · split
    · rw [List.sum_cons]
      omega
    · omega

end DualPart

namespace SignatureCounts

open DualPart

/-- A nonterminal balanced pair in B uses both d and cr terms of the recursion. -/
theorem corrected_B_222 :
    ∀ u, coeff (termsB [2, 2, 2] ∅) u = coeff (recurse true [2, 2, 2]).all u := by
  apply (agrees_iff _ _).mp
  simp only [termsB, signatureTerms, atSelection, shapes, regular,
    List.mergeSort_eq_insertionSort]
  decide +kernel

end SignatureCounts

namespace DualPart

open SignatureCounts

/-- The three direct distributions in B or D, using both labels in B. -/
def byTail (dp : DualPart) (isB : Bool) (wp : PPSet) : Triple :=
  if isB then classify (atSelection dp .Bplus wp ++ atSelection dp .Bminus wp)
  else classify (atSelection dp .D wp)

/-- A finite check of the entire recurrence output for one dual partition.
It tests every selection, all three tail classes and all signatures. -/
def checkRecurrence (dp : DualPart) (isB : Bool) : Bool :=
  (selectionList dp (if isB then .Bplus else .D)).all fun wp ↦
    let f := byTail dp isB wp
    let g := recurse isB (regular dp)
    agrees f.d g.d && agrees f.cr g.cr && agrees f.s g.s

theorem checkRecurrence_iff (dp : DualPart) (isB : Bool) :
    checkRecurrence dp isB = true ↔
      ∀ wp ∈ selections dp (if isB then .Bplus else .D), ∀ c u,
        coeff ((byTail dp isB wp).get c) u =
          coeff ((recurse isB (regular dp)).get c) u := by
  simp only [checkRecurrence, List.all_eq_true, mem_selectionList, Bool.and_eq_true, agrees_iff]
  constructor
  · intro h wp hw c
    cases c with
    | DD => exact (h wp hw).1.1
    | RC => exact (h wp hw).1.2
    | SS => exact (h wp hw).2
  · intro h wp hw
    exact ⟨⟨h wp hw .DD, h wp hw .RC⟩, h wp hw .SS⟩

end DualPart
