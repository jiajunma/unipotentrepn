import CombUnipotent.MYD.TailCorrection

set_option backward.isDefEq.respectTransparency false

/-!
# The two lifts in [BMSZ, Lemma 11.5]

The input is a single summand E from the second descent. The outer painting
supplies the corrected tail and exponent. We state the numerical hypotheses
needed from the descent explicitly. In the split case the two inner summands
share the exponent computed before truncation. The outer lift may kill either
summand, and the surviving terms retain the order of the actual flatMap.
-/

namespace ILS

/-- Augmentation as a list contribution. A negative parameter contributes zero. -/
def checkedAugment (a b : ℤ) (E : ILS) : List ILS :=
  if 0 ≤ a ∧ 0 ≤ b then [augment (a, b) E] else []

theorem checkedAugment_of_neg {a b : ℤ} (E : ILS) (h : a < 0 ∨ b < 0) :
    checkedAugment a b E = [] := by
  rw [checkedAugment, if_neg (by omega)]

theorem checkedAugment_of_nonneg {a b : ℤ} (E : ILS) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    checkedAugment a b E = [augment (a, b) E] := if_pos ⟨ha, hb⟩

/-- Hypotheses on one term, with n the intermediate balanced signature
component and (p,q) the final signature. The last two equalities are what
(11.7) or (11.9) and the shape identity supply. -/
structure TwoStepData (τ : PBP) (E : ILS) (n p q : ℤ) : Prop where
  ortho : τ.γ = .Bplus ∨ τ.γ = .Bminus ∨ τ.γ = .D
  parity : ((sign E).1 + (sign E).2) % 2 = if τ.γ = .D then 0 else 1
  tailP : p - 2 * n + (sign E).2 = τ.paperTailSignature.1
  tailQ : q - 2 * n + (sign E).1 = τ.paperTailSignature.2

variable {τ : PBP} {E : ILS} {n p q k : ℤ}

theorem TwoStepData.of_offset {c : ℤ}
    (hg : τ.γ = .Bplus ∨ τ.γ = .Bminus ∨ τ.γ = .D)
    (hd : ((sign E).1 + (sign E).2) % 2 = if τ.γ = .D then 0 else 1)
    (hp : p = c + (sign E).1 + τ.paperTailSignature.1)
    (hq : q = c + (sign E).2 + τ.paperTailSignature.2)
    (hn : 2 * n = c + (sign E).1 + (sign E).2) :
    TwoStepData τ E n p q :=
  ⟨hg, hd, by omega, by omega⟩

theorem TwoStepData.difference (h : TwoStepData τ E n p q) :
    p - q = (sign E).1 - (sign E).2 +
      (τ.paperTailSignature.1 - τ.paperTailSignature.2) := by
  have := h.tailP
  have := h.tailQ
  omega

/-- Each term of the untwisted inner lift is tested for the outer augmentation
after the two character twists have been combined. -/
theorem twoStep_terms (h : TwoStepData τ E n p q) :
    (thetaLift E τ.γ.dualDescent n n).flatMap (fun G ↦ thetaLift G τ.γ p q) =
      (thetaLiftToCMTerms E n).flatMap fun F ↦
        checkedAugment (p - (sign F).1 - (firstColSign F).2)
          (q - (sign F).2 - (firstColSign F).1) (charTwistCM F τ.paperGammaTau) := by
  have hd := h.parity
  rcases h.ortho with hg | hg | hg
  · simp [hg] at hd
    simp only [hg, RootType.dualDescent, thetaLift, thetaLift_BM, List.flatMap_map,
      thetaLift_MB, charTwistCM_sign, charTwistCM_firstColSign,
      PBP.paperGammaTau_B_two_step τ _ p q _ _ hd h.difference, checkedAugment, ge_iff_le]
  · simp [hg] at hd
    simp only [hg, RootType.dualDescent, thetaLift, thetaLift_BM, List.flatMap_map,
      thetaLift_MB, charTwistCM_sign, charTwistCM_firstColSign,
      PBP.paperGammaTau_B_two_step τ _ p q _ _ hd h.difference, checkedAugment, ge_iff_le]
  · rw [if_pos hg] at hd
    simp only [hg, RootType.dualDescent, thetaLift, thetaLift_DC, List.flatMap_map,
      thetaLift_CD, charTwistCM_sign, charTwistCM_firstColSign,
      PBP.paperGammaTau_D_two_step τ _ p q _ _ hd h.difference, checkedAugment, ge_iff_le]

/-- Pointwise (11.11) between the pre-twist and the post-twist.
Here E already includes the possible determinant pre-twist. -/
theorem twoStep_standard (h : TwoStepData τ E n p q)
    (ha : n - (sign E).1 - (firstColSign E).2 = k)
    (hb : n - (sign E).2 - (firstColSign E).1 = k) (hk : 0 ≤ k) :
    (thetaLift E τ.γ.dualDescent n n).flatMap (fun G ↦ thetaLift G τ.γ p q) =
      checkedAugment τ.paperTailSignature.1 τ.paperTailSignature.2
        (charTwistCM (augment (k, k) E) τ.paperGammaTau) := by
  rw [twoStep_terms h]
  have hs : sign (augment (k, k) E) = (n, n) := by
    rw [augment, sign_cons_nonneg _ _ hk hk]
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  have hf : firstColSign (augment (k, k) E) = (n - (sign E).1, n - (sign E).2) := by
    rw [augment, firstColSign_cons, Int.natAbs_of_nonneg hk]
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  have hp := h.tailP
  have hq := h.tailQ
  simp only [thetaLiftToCMTerms, ha, hb, ge_iff_le, hk, and_self, ↓reduceIte,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, hs, hf]
  rw [show p - n - (n - (sign E).2) = τ.paperTailSignature.1 by omega,
      show q - n - (n - (sign E).1) = τ.paperTailSignature.2 by omega]

/-- The positive first-coordinate truncation, with its survival test. -/
def cutPlus : ILS → List ILS
  | [] => []
  | (x, y) :: rest => if 0 < x then [(x - 1, y) :: rest] else []

/-- The positive second-coordinate truncation, with its survival test. -/
def cutMinus : ILS → List ILS
  | [] => []
  | (x, y) :: rest => if 0 < y then [(x, y - 1) :: rest] else []

theorem cutPlus_singleton (E : ILS) (c : ℤ) :
    ACResult.truncPlus [(c, E)] = (cutPlus E).map (c, ·) := by
  cases E with
  | nil => rfl
  | cons x rest =>
    by_cases hx : 0 < x.1
    · simp [ACResult.truncPlus, cutPlus, hx, show x.1 ≥ 1 by omega]
    · simp [ACResult.truncPlus, cutPlus, hx, show ¬ x.1 ≥ 1 by omega]

theorem cutMinus_singleton (E : ILS) (c : ℤ) :
    ACResult.truncMinus [(c, E)] = (cutMinus E).map (c, ·) := by
  cases E with
  | nil => rfl
  | cons x rest =>
    by_cases hx : 0 < x.2
    · simp [ACResult.truncMinus, cutMinus, hx, show x.2 ≥ 1 by omega]
    · simp [ACResult.truncMinus, cutMinus, hx, show ¬ x.2 ≥ 1 by omega]

theorem split_terms
    (ha : n - (sign E).1 - (firstColSign E).2 = -1)
    (hb : n - (sign E).2 - (firstColSign E).1 = -1) :
    thetaLiftToCMTerms E n =
      (cutPlus E).map (augment (0, 0)) ++ (cutMinus E).map (augment (0, 0)) := by
  simp only [thetaLiftToCMTerms, ha, hb, if_neg (show ¬ ((-1 : ℤ) ≥ 0 ∧ -1 ≥ 0) by omega),
    true_or, ↓reduceIte]
  cases E with
  | nil => rfl
  | cons xy rest =>
    simp only [cutPlus, cutMinus, gt_iff_lt, apply_ite (List.map _), List.map_nil, List.map_cons]

/-- Intermediate signatures for (11.13), before the two character twists.
They also hold after either twist by invariance of both signatures. -/
theorem split_sign_plus
    (ha : n - (sign E).1 - (firstColSign E).2 = -1)
    (hb : n - (sign E).2 - (firstColSign E).1 = -1)
    {F : ILS} (hF : F ∈ cutPlus E) :
    sign (augment (0, 0) F) = (n, n) ∧
      firstColSign (augment (0, 0) F) = (n - (sign E).1 + 1, n - (sign E).2) := by
  cases E with
  | nil => simp [cutPlus] at hF
  | cons xy rest =>
    obtain ⟨x, y⟩ := xy
    simp only [cutPlus, List.mem_ite_nil_right, List.mem_singleton] at hF
    obtain ⟨hx, rfl⟩ := hF
    rw [sign_augment_zero, sign_dec_fst x y rest hx, firstColSign_dec_fst x y rest hx,
      augment, firstColSign_cons (0, 0), firstColSign_dec_fst x y rest hx]
    simp only [Prod.mk.injEq, Int.natAbs_zero, Nat.cast_zero, zero_add]
    omega

/-- Intermediate signatures for (11.14). -/
theorem split_sign_minus
    (ha : n - (sign E).1 - (firstColSign E).2 = -1)
    (hb : n - (sign E).2 - (firstColSign E).1 = -1)
    {F : ILS} (hF : F ∈ cutMinus E) :
    sign (augment (0, 0) F) = (n, n) ∧
      firstColSign (augment (0, 0) F) = (n - (sign E).1, n - (sign E).2 + 1) := by
  cases E with
  | nil => simp [cutMinus] at hF
  | cons xy rest =>
    obtain ⟨x, y⟩ := xy
    simp only [cutMinus, List.mem_ite_nil_right, List.mem_singleton] at hF
    obtain ⟨hy, rfl⟩ := hF
    rw [sign_augment_zero, sign_dec_snd x y rest hy, firstColSign_dec_snd x y rest hy,
      augment, firstColSign_cons (0, 0), firstColSign_dec_snd x y rest hy]
    simp only [Prod.mk.injEq, Int.natAbs_zero, Nat.cast_zero, zero_add]
    omega

private theorem flatMap_eq_of_mem {xs : List ILS} {f g : ILS → List ILS}
    (h : ∀ x ∈ xs, f x = g x) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.flatMap_cons, h x List.mem_cons_self,
      ih (fun y hy ↦ h y (List.mem_cons_of_mem _ hy))]

/-- Pointwise (11.12)–(11.14) before the final orthogonal post-twist.
The positive truncation lowers the second outer parameter, the negative
truncation lowers the first. This is exact list equality in branch order. -/
theorem twoStep_split (h : TwoStepData τ E n p q)
    (ha : n - (sign E).1 - (firstColSign E).2 = -1)
    (hb : n - (sign E).2 - (firstColSign E).1 = -1) :
    (thetaLift E τ.γ.dualDescent n n).flatMap (fun G ↦ thetaLift G τ.γ p q) =
      (cutPlus E).flatMap (fun F ↦
        checkedAugment τ.paperTailSignature.1 (τ.paperTailSignature.2 - 1)
          (charTwistCM (augment (0, 0) F) τ.paperGammaTau)) ++
      (cutMinus E).flatMap (fun F ↦
        checkedAugment (τ.paperTailSignature.1 - 1) τ.paperTailSignature.2
          (charTwistCM (augment (0, 0) F) τ.paperGammaTau)) := by
  rw [twoStep_terms h, split_terms ha hb, List.flatMap_append, List.flatMap_map,
    List.flatMap_map]
  have hp := h.tailP
  have hq := h.tailQ
  apply congrArg₂ (· ++ ·)
  · apply flatMap_eq_of_mem
    intro F hF
    obtain ⟨hs, hf⟩ := split_sign_plus ha hb hF
    simp only [hs, hf]
    rw [show p - n - (n - (sign E).2) = τ.paperTailSignature.1 by omega,
        show q - n - (n - (sign E).1 + 1) = τ.paperTailSignature.2 - 1 by omega]
  · apply flatMap_eq_of_mem
    intro F hF
    obtain ⟨hs, hf⟩ := split_sign_minus ha hb hF
    simp only [hs, hf]
    rw [show p - n - (n - (sign E).2 + 1) = τ.paperTailSignature.1 - 1 by omega,
        show q - n - (n - (sign E).1) = τ.paperTailSignature.2 by omega]

end ILS

/-- Both entries of the actual tail signature are sums of nonnegative weights. -/
theorem PBP.paperTailSignature_nonneg (τ : PBP) :
    0 ≤ τ.paperTailSignature.1 ∧ 0 ≤ τ.paperTailSignature.2 := by
  unfold paperTailSignature
  induction τ.paperTailSymbols with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, Prod.fst_add, Prod.snd_add]
    exact ⟨add_nonneg x.tailContrib_nonneg.1 ih.1, add_nonneg x.tailContrib_nonneg.2 ih.2⟩

namespace ILS

variable {τ : PBP} {E : ILS} {n p q k : ℤ}

/-- The determinant pre-twist in the inner step of (11.11). -/
def innerPreTwist (E : ILS) (ε : Fin 2) : ILS :=
  if ε = 1 then twistBD E (-1) (-1) else E

theorem innerPreTwist_sign (E : ILS) (ε : Fin 2) :
    sign (innerPreTwist E ε) = sign E := by
  unfold innerPreTwist
  split
  · exact twistBD_sign _ _ _ (.inr rfl) (.inr rfl)
  · rfl

theorem innerPreTwist_firstColSign (E : ILS) (ε : Fin 2) :
    firstColSign (innerPreTwist E ε) = firstColSign E := by
  unfold innerPreTwist
  split
  · exact twistBD_firstColSign _ _ _ (.inr rfl) (.inr rfl)
  · rfl

theorem TwoStepData.innerPreTwist (h : TwoStepData τ E n p q) (ε : Fin 2) :
    TwoStepData τ (ILS.innerPreTwist E ε) n p q := by
  refine ⟨h.ortho, ?_, ?_, ?_⟩
  · rw [innerPreTwist_sign]; exact h.parity
  · rw [innerPreTwist_sign]; exact h.tailP
  · rw [innerPreTwist_sign]; exact h.tailQ

/-- Equation (11.11) including the inner determinant twist. Since the
two actual tail entries are nonnegative the result has exactly one term. -/
theorem twoStep_standard_pre (h : TwoStepData τ E n p q)
    (ha : n - (sign E).1 - (firstColSign E).2 = k)
    (hb : n - (sign E).2 - (firstColSign E).1 = k) (hk : 0 ≤ k) (ε : Fin 2) :
    (thetaLift (innerPreTwist E ε) τ.γ.dualDescent n n).flatMap
      (fun G ↦ thetaLift G τ.γ p q) =
      [augment τ.paperTailSignature
        (charTwistCM (augment (k, k) (innerPreTwist E ε)) τ.paperGammaTau)] := by
  rw [twoStep_standard (h.innerPreTwist ε)
    (by rw [innerPreTwist_sign, innerPreTwist_firstColSign]; exact ha)
    (by rw [innerPreTwist_sign, innerPreTwist_firstColSign]; exact hb) hk,
    checkedAugment_of_nonneg _ τ.paperTailSignature_nonneg.1 τ.paperTailSignature_nonneg.2]

/-- In the balanced case, the pair of rows (2,3) cannot survive as (1,2)
in the descended selection. The exponent at the inner step is zero. -/
theorem preTwist_bit_balanced {γ δ : RootType} {wp : PPSet} {row : ℕ → ℕ}
    (hd : γ.IsLiftFrom δ) (hcm : δ = .C ∨ δ = .M)
    (hw : wp.IsPrimitiveFor γ row) (he : row 2 = row 3) :
    PPSet.epsilon (wp.descend γ) = 0 := by
  have hn : 0 ∉ wp.descend γ := by
    intro hi
    have hp := (PPSet.hasPair_one (wp.descend γ) δ).mpr ⟨hcm, hi⟩
    have h₂ := (wp.hasPair_descend hd (show 0 < 1 by decide)).mp hp
    have hlt : row 3 < row 2 := (hw 2 h₂).1
    exact (ne_of_lt hlt) he.symm
  simp [PPSet.epsilon, hn]

/-- Exact number of surviving contributions in (11.12). The two tests in
each branch are independent. A missing first row counts as two zero marks. -/
theorem twoStep_split_length (h : TwoStepData τ E n p q)
    (ha : n - (sign E).1 - (firstColSign E).2 = -1)
    (hb : n - (sign E).2 - (firstColSign E).1 = -1) :
    ((thetaLift E τ.γ.dualDescent n n).flatMap (fun G ↦ thetaLift G τ.γ p q)).length =
      (if 0 < (E.headD (0, 0)).1 ∧ 0 < τ.paperTailSignature.2 then 1 else 0) +
      (if 0 < (E.headD (0, 0)).2 ∧ 0 < τ.paperTailSignature.1 then 1 else 0) := by
  rw [twoStep_split h ha hb, List.length_append]
  have hp := τ.paperTailSignature_nonneg.1
  have hq := τ.paperTailSignature_nonneg.2
  cases E with
  | nil => simp [cutPlus, cutMinus]
  | cons xy rest =>
    apply congrArg₂ (· + ·)
    · by_cases hx : 0 < xy.1
      · simp only [cutPlus, List.headD, hx, ↓reduceIte, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, checkedAugment, hp, true_and]
        split_ifs <;> (try simp) <;> omega
      · simp [cutPlus, hx]
    · by_cases hy : 0 < xy.2
      · simp only [cutMinus, List.headD, hy, ↓reduceIte, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, checkedAugment, hq, and_true, true_and]
        split_ifs <;> (try simp) <;> omega
      · simp [cutMinus, hy]

end ILS
