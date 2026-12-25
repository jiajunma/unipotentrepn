import CombUnipotent.MYD.TwoStep
import CombUnipotent.MYD.TailCorrection

/-! # First pairs and the induction step for the truncation tests -/

namespace ACResult
open scoped Classical

/-- The outer augmentation in Lemma 11.5 followed by the sign twist. -/
def family (L : ACResult) (a b : ℤ) (ε : Fin 2) : ACResult :=
  if 0 ≤ a ∧ 0 ≤ b then
    let A := L.augment (a,b)
    if ε = 1 then A.twistBD 1 (-1) else A
  else []

theorem family_nonempty (L : ACResult) (a b : ℤ) (ε : Fin 2) :
    L.family a b ε ≠ [] ↔ L ≠ [] ∧ 0 ≤ a ∧ 0 ≤ b := by
  by_cases ha : 0 ≤ a ∧ 0 ≤ b
  · simp only [family, if_pos ha]
    split <;> simp [twistBD, augment, ha.1, ha.2]
  · simp [family, ha]

/-- All three cases of Lemma 11.6, including survival inequalities. -/
theorem family_head (L : ACResult) (a b : ℤ) (ε : Fin 2) :
    ∀ r ∈ L.family a b ε, 0 ≤ a ∧ 0 ≤ b ∧
      r.2.head? = some (a, if ε = 1 then -b else b) := by
  intro r hr
  rw [family] at hr
  split at hr
  · rename_i h
    refine ⟨h.1,h.2,postTwist_BD_first_entry _ ε a b ?_ r hr⟩
    intro y hy
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hy
    rfl
  · simp at hr

private theorem truncation_test (L : ACResult) (a b : ℤ)
    (h : ∀ r ∈ L, r.2.head? = some (a,b)) :
    (L.truncPlus ≠ [] ↔ L ≠ [] ∧ 1 ≤ a) ∧ (L.truncMinus ≠ [] ↔ L ≠ [] ∧ 1 ≤ b) := by
  have hc := head_some_to_cons L _ _ h
  simp only [truncPlus, truncMinus, ne_eq, List.filterMap_eq_nil_iff]
  have ne : L = [] ↔ ∀ r, r ∉ L := List.eq_nil_iff_forall_not_mem
  rw [ne]
  constructor <;> constructor
  all_goals
    push_neg
    first
    | rintro ⟨r,hr,hv⟩
      obtain ⟨t,ht⟩ := hc r hr
      simp [ht] at hv
      exact ⟨⟨_,hr⟩,hv⟩
    | rintro ⟨⟨r,hr⟩,hv⟩
      obtain ⟨t,ht⟩ := hc r hr
      exact ⟨r,hr,by simp [ht,hv]⟩


theorem family_plus (L : ACResult) (a b : ℤ) (ε : Fin 2) :
    (L.family a b ε).truncPlus ≠ [] ↔ L ≠ [] ∧ 1 ≤ a ∧ 0 ≤ b := by
  rw [(truncation_test _ _ _ (fun r hr ↦ (family_head L a b ε r hr).2.2)).1,
    family_nonempty]
  grind

theorem family_minus (L : ACResult) (a b : ℤ) (ε : Fin 2) :
    (L.family a b ε).truncMinus ≠ [] ↔ L ≠ [] ∧ 0 ≤ a ∧ 1 ≤ b ∧ ε = 0 := by
  rw [(truncation_test _ _ _ (fun r hr ↦ (family_head L a b ε r hr).2.2)).2,
    family_nonempty]
  fin_cases ε <;> simp <;> grind

/-- The conclusions of Proposition 11.8(a--d), for an orthogonal tail x. -/
def TailTests (L : ACResult) (x : DRCSymbol) : Prop :=
  L ≠ [] ∧ (L.truncPlus ≠ [] ↔ x ≠ .s) ∧ (L.truncMinus ≠ [] ↔ x = .d)

theorem tailTests_standard {τ : PBP} (ht : τ.HasTail) {x : DRCSymbol}
    (he : τ.paperTailSymbol = some x) {L : ACResult} (hn : L ≠ []) :
    (L.family τ.paperTailSignature.1 τ.paperTailSignature.2 τ.epsilon).TailTests x := by
  have hb := PBP.paperTail_bounds ht he
  rw [TailTests, family_nonempty, family_plus, family_minus]
  cases x <;> simp_all only [ne_eq, reduceCtorEq] <;> grind

private theorem append_nonempty (L R : ACResult) : L ++ R ≠ [] ↔ L ≠ [] ∨ R ≠ [] := by
  simp only [ne_eq, List.append_eq_nil_iff]
  tauto

private theorem plus_append (L R : ACResult) :
    (L ++ R).truncPlus = L.truncPlus ++ R.truncPlus := List.filterMap_append

private theorem minus_append (L R : ACResult) :
    (L ++ R).truncMinus = L.truncMinus ++ R.truncMinus := List.filterMap_append

/-- Distinct witnesses in the balanced d case contribute at least two
to the second weight, even when all remaining entries are r. -/
theorem tail_second_weight (l : List DRCSymbol) :
    (if DRCSymbol.d ∈ l then (1 : ℤ) else 0) + (if DRCSymbol.c ∈ l ∨ DRCSymbol.s ∈ l then 1 else 0) ≤
      (l.map DRCSymbol.tailContrib).sum.2 := by
  induction l with
  | nil => simp
  | cons y l ih =>
    cases y <;> simp only [List.mem_cons, List.map_cons, List.sum_cons, Prod.snd_add,
      DRCSymbol.tailContrib, reduceCtorEq, true_or, false_or, ↓reduceIte] <;> grind


/-- In the balanced case (11.8) ensures a plus input. If the minus input
is absent, some tail entry is s or c, so its second weight is positive. -/
theorem tailTests_split {τ : PBP} (ht : τ.HasTail) {x : DRCSymbol}
    (he : τ.paperTailSymbol = some x) {L R : ACResult} (hl : L ≠ [])
    (hr : R ≠ [] ∨ .s ∈ τ.paperTailSymbols ∨ .c ∈ τ.paperTailSymbols) :
    ((L.family τ.paperTailSignature.1 (τ.paperTailSignature.2 - 1) τ.epsilon) ++
     (R.family (τ.paperTailSignature.1 - 1) τ.paperTailSignature.2 τ.epsilon)).TailTests x := by
  have hb := PBP.paperTail_bounds ht he
  have hq : R ≠ [] ∨ τ.paperTailSignature.2 ≠ 0 := by
    rcases hr with h|h|h
    · exact Or.inl h
    · exact Or.inr fun hz ↦ DRCSymbol.noConfusion ((τ.paperTailSignature_snd_zero_iff.mp hz) _ h)
    · exact Or.inr fun hz ↦ DRCSymbol.noConfusion ((τ.paperTailSignature_snd_zero_iff.mp hz) _ h)
  have hd : x = .d → R ≠ [] ∨ 2 ≤ τ.paperTailSignature.2 := by
    rintro rfl
    have hd : .d ∈ τ.paperTailSymbols := List.argmax_mem (f := DRCSymbol.layerOrd) he
    rcases hr with h|h
    · exact .inl h
    · have htwo := tail_second_weight τ.paperTailSymbols
      rw [if_pos hd, if_pos h.symm] at htwo
      exact .inr htwo
  simp only [TailTests, plus_append, minus_append, append_nonempty, family_plus, family_minus,
    family_nonempty]
  cases x <;> simp only [ne_eq, reduceCtorEq] at hb ⊢ <;> grind

end ACResult

namespace ACResult

/-- Apply the post-twist of the orthogonal step to a list of terms. -/
def post (L : ACResult) (ε : Fin 2) : ACResult :=
  if ε = 1 then L.twistBD 1 (-1) else L

theorem family_eq (L : ACResult) (a b : ℤ) (ε : Fin 2) :
    L.family a b ε = post (L.flatMap fun r ↦
      (ILS.checkedAugment a b r.2).map (r.1, ·)) ε := by
  by_cases ha : 0 ≤ a ∧ 0 ≤ b
  · have hm : L.flatMap (fun r ↦ (ILS.checkedAugment a b r.2).map (r.1, ·)) =
        L.augment (a,b) := by
      induction L with
      | nil => rfl
      | cons r L ih => rw [List.flatMap_cons, ih, ILS.checkedAugment_of_nonneg _ ha.1 ha.2]; rfl
    rw [hm, family, if_pos ha]; rfl
  · have hm : L.flatMap (fun r ↦ (ILS.checkedAugment a b r.2).map (r.1, ·)) = [] := by
      induction L with
      | nil => rfl
      | cons r L ih => rw [List.flatMap_cons, ih, ILS.checkedAugment, if_neg ha]; rfl
    rw [hm, family, if_neg ha]
    simp [post, twistBD]

private theorem post_append (A B : ACResult) (ε : Fin 2) :
    (A ++ B).post ε = A.post ε ++ B.post ε := by
  by_cases h : ε = 1 <;> simp [post,h,twistBD]

/-- Include the full post-twist of (11.2), term by term. -/
theorem two_lifts_singleton (τ : PBP) (E : ILS) (c n p q : ℤ)
    (hg : τ.γ = .Bplus ∨ τ.γ = .Bminus ∨ τ.γ = .D) :
    AC.step (AC.step [(c,E)] τ.γ.dualDescent n n 0 0) τ.γ p q τ.epsilon 0 =
      post (((E.thetaLift τ.γ.dualDescent n n).flatMap fun G ↦ G.thetaLift τ.γ p q).map
        (c, ·)) τ.epsilon := by
  rcases hg with h|h|h <;>
    simp [h, AC.step, RootType.dualDescent, thetaLift, post, List.flatMap_map, List.map_flatMap]

/-- In either balanced branch the two inner operations preserve coefficients. -/
def intermediate (L : ACResult) (τ : PBP) (k : ℤ) : ACResult :=
  L.map fun r ↦ (r.1, ILS.charTwistCM (ILS.augment (k,k) r.2) τ.paperGammaTau)

theorem two_lifts_standard {τ : PBP} {E : ILS} {n p q k : ℤ}
    (h : ILS.TwoStepData τ E n p q) (c : ℤ)
    (ha : n - E.sign.1 - E.firstColSign.2 = k)
    (hb : n - E.sign.2 - E.firstColSign.1 = k) (hk : 0 ≤ k) :
    AC.step (AC.step [(c,E)] τ.γ.dualDescent n n 0 0) τ.γ p q τ.epsilon 0 =
      ((intermediate [(c,E)] τ k).family τ.paperTailSignature.1 τ.paperTailSignature.2
        τ.epsilon) := by
  rw [two_lifts_singleton τ E c n p q h.ortho, ILS.twoStep_standard h ha hb hk, family_eq]
  simp [intermediate]

theorem two_lifts_split {τ : PBP} {E : ILS} {n p q : ℤ}
    (h : ILS.TwoStepData τ E n p q) (c : ℤ)
    (ha : n - E.sign.1 - E.firstColSign.2 = -1)
    (hb : n - E.sign.2 - E.firstColSign.1 = -1) :
    AC.step (AC.step [(c,E)] τ.γ.dualDescent n n 0 0) τ.γ p q τ.epsilon 0 =
      ((intermediate (truncPlus [(c,E)]) τ 0).family τ.paperTailSignature.1
        (τ.paperTailSignature.2 - 1) τ.epsilon) ++
      ((intermediate (truncMinus [(c,E)]) τ 0).family (τ.paperTailSignature.1 - 1)
        τ.paperTailSignature.2 τ.epsilon) := by
  rw [two_lifts_singleton τ E c n p q h.ortho, ILS.twoStep_split h ha hb,
    List.map_append, post_append, family_eq, family_eq, ILS.cutPlus_singleton, ILS.cutMinus_singleton]
  simp only [intermediate, List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def]

end ACResult

namespace ACResult

theorem step_append (A B : ACResult) (γ : RootType) (p q : ℤ) (e w : Fin 2) :
    AC.step (A ++ B) γ p q e w = AC.step A γ p q e w ++ AC.step B γ p q e w := by
  unfold AC.step
  split_ifs <;> simp [thetaLift, twistBD]

private theorem family_append (A B : ACResult) (a b : ℤ) (e : Fin 2) :
    family (A ++ B) a b e = family A a b e ++ family B a b e := by
  simp only [family_eq, List.flatMap_append, post_append]

/-- Pre-twist of the inner diagram in (11.11). -/
def pre (L : ACResult) (w : Fin 2) := L.map fun r ↦ (r.1, ILS.innerPreTwist r.2 w)

/-- List form of (11.11), with both twists. -/
theorem standard_cycle (L : ACResult) (τ : PBP) (n p q k : ℤ) (w : Fin 2) (hk : 0 ≤ k)
    (h : ∀ r ∈ L, ILS.TwoStepData τ r.2 n p q ∧
      n - (ILS.sign r.2).1 - (ILS.firstColSign r.2).2 = k ∧
      n - (ILS.sign r.2).2 - (ILS.firstColSign r.2).1 = k) :
    AC.step (AC.step L τ.γ.dualDescent n n 0 w) τ.γ p q τ.epsilon 0 =
      family (intermediate (L.pre w) τ k) τ.paperTailSignature.1 τ.paperTailSignature.2
        τ.epsilon := by
  induction L with
  | nil =>
    simp [AC.step, twistBD, thetaLift, family, augment, intermediate, pre]
  | cons r L ih =>
    obtain ⟨hd, ha, hb⟩ := h r List.mem_cons_self
    have hs : AC.step [r] τ.γ.dualDescent n n 0 w =
        AC.step [(r.1, ILS.innerPreTwist r.2 w)] τ.γ.dualDescent n n 0 0 := by
      rcases hd.ortho with hg|hg|hg <;> by_cases hw : w = 1 <;>
        simp [AC.step, hg, hw, RootType.dualDescent, ILS.innerPreTwist, twistBD]
    have he := two_lifts_standard (hd.innerPreTwist w) r.1
      (by rw [ILS.innerPreTwist_sign, ILS.innerPreTwist_firstColSign]; exact ha)
      (by rw [ILS.innerPreTwist_sign, ILS.innerPreTwist_firstColSign]; exact hb) hk
    rw [show r :: L = [r] ++ L from rfl, step_append, step_append, hs, he,
      ih (fun _ hr ↦ h _ (List.mem_cons_of_mem _ hr))]
    simp only [pre, intermediate, List.map_append, family_append, List.map_cons, List.map_nil]

/-- Formulas (11.12)--(11.14) hold up to the ordering of the two families.
This comparison keeps all multiplicities. -/
theorem split_cycle (L : ACResult) (τ : PBP) (n p q : ℤ)
    (h : ∀ r ∈ L, ILS.TwoStepData τ r.2 n p q ∧
      n - (ILS.sign r.2).1 - (ILS.firstColSign r.2).2 = -1 ∧
      n - (ILS.sign r.2).2 - (ILS.firstColSign r.2).1 = -1) :
    (AC.step (AC.step L τ.γ.dualDescent n n 0 0) τ.γ p q τ.epsilon 0).Perm
      (((intermediate L.truncPlus τ 0).family τ.paperTailSignature.1
        (τ.paperTailSignature.2 - 1) τ.epsilon) ++
      ((intermediate L.truncMinus τ 0).family (τ.paperTailSignature.1 - 1)
        τ.paperTailSignature.2 τ.epsilon)) := by
  induction L with
  | nil =>
    simp [AC.step, twistBD, thetaLift, family, augment, intermediate, truncPlus, truncMinus]
  | cons r L ih =>
    obtain ⟨hd, ha, hb⟩ := h r List.mem_cons_self
    have step := ih (fun _ hr ↦ h _ (List.mem_cons_of_mem _ hr))
    rw [show r :: L = [r] ++ L from rfl, step_append, step_append, two_lifts_split hd r.1 ha hb,
      plus_append, minus_append]
    simp only [intermediate, List.map_append, family_append]
    refine (List.Perm.append_left _ step).trans ?_
    simp only [List.append_assoc]
    exact List.Perm.append_left _ (by
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.Perm.append_right _ List.perm_append_comm)

end ACResult

namespace ACResult

private theorem ne_of_perm {A B : ACResult} (h : A.Perm B) : A ≠ [] ↔ B ≠ [] := by
  rw [← List.length_pos_iff, ← List.length_pos_iff, h.length_eq]

theorem TailTests.perm {A B : ACResult} {x : DRCSymbol} (ha : A.TailTests x)
    (h : A.Perm B) : B.TailTests x := by
  unfold TailTests at *
  rw [← ne_of_perm h, truncPlus, truncMinus, ← ne_of_perm (h.filterMap _),
    ← ne_of_perm (h.filterMap _)]
  exact ha

/-- Induction step for Proposition 11.8 when the inner lift is standard. -/
theorem standard_tests {τ : PBP} {x : DRCSymbol} (ht : τ.HasTail)
    (he : τ.paperTailSymbol = some x) {L : ACResult} (hn : L ≠ [])
    (n p q k : ℤ) (w : Fin 2) (hk : 0 ≤ k)
    (h : ∀ r ∈ L, ILS.TwoStepData τ r.2 n p q ∧
      n - (ILS.sign r.2).1 - (ILS.firstColSign r.2).2 = k ∧
      n - (ILS.sign r.2).2 - (ILS.firstColSign r.2).1 = k) :
    (AC.step (AC.step L τ.γ.dualDescent n n 0 w) τ.γ p q τ.epsilon 0).TailTests x := by
  rw [standard_cycle _ _ _ _ _ _ _ hk h]
  exact tailTests_standard ht he (by simp [intermediate, pre, hn])

/-- The balanced induction step uses exactly the alternatives in (11.8). -/
theorem split_tests {τ : PBP} {x y : DRCSymbol} (ht : τ.HasTail)
    (he : τ.paperTailSymbol = some x) {L : ACResult} (ih : L.TailTests y)
    (hi : y = .d ∨ ((y = .r ∨ y = .c) ∧
      (.s ∈ τ.paperTailSymbols ∨ .c ∈ τ.paperTailSymbols)))
    (n p q : ℤ)
    (h : ∀ r ∈ L, ILS.TwoStepData τ r.2 n p q ∧
      n - (ILS.sign r.2).1 - (ILS.firstColSign r.2).2 = -1 ∧
      n - (ILS.sign r.2).2 - (ILS.firstColSign r.2).1 = -1) :
    (AC.step (AC.step L τ.γ.dualDescent n n 0 0) τ.γ p q τ.epsilon 0).TailTests x := by
  refine TailTests.perm ?_ (split_cycle L τ n p q h).symm
  apply tailTests_split ht he
  · have hp := ih.2.1.mpr (by grind)
    simp [intermediate, hp]
  · rcases hi with hd|⟨_,hu⟩
    · have hn := ih.2.2.mpr hd
      left
      simp [intermediate, hn]
    · exact .inr hu

end ACResult
