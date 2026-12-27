import CombUnipotent.CountingProof.SignatureSupportB

/-!
# Simultaneous B label and tail class restrictions

A rectangular input with an odd number of rows imposes an extra parity
condition after separating the labels. The two labels together fill the
entire interval in each class.
-/

namespace SignatureCounts

variable {l r : Terms}

theorem Adjacent.right_zero (h : Adjacent l r) (i : ℕ) : coeff r (i,0) = 0 := by
  have he : coeff (shift (0,1) l) (i+1,0) = coeff (shift (1,0) r) (i+1,0) :=
    (show List.Perm _ _ from h).count_eq _
  simpa [coeff_shift] using he.symm

theorem Adjacent.mem_next (h : Adjacent l r) (i j : ℕ) :
    (i+1,j) ∈ l ↔ (i,j+1) ∈ r := by
  rw [← List.count_pos_iff, ← List.count_pos_iff]
  exact iff_of_eq (congrArg (0 < ·) (h.next i j))

private theorem adjacent_nu (k z : ℕ) :
    Adjacent (shift (2,z) (nuTerms k)) (shift (1,z+1) (nuTerms k)) := by
  apply List.Perm.of_eq
  simp only [shift, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro u _
  apply Prod.ext <;> dsimp only <;> omega

/-- Split a product after moving one power of q to p in the inner factor. -/
private theorem split_inner {p m : Terms} {f : Terms}
    (hf : f.Perm (p ++ m)) (z : ℕ) (t : Terms) :
    (product z t f).Perm (product z t p ++ product z t m) := by
  apply (product_perm hf z t).trans
  induction t with
  | nil => exact .refl _
  | cons u t ih =>
    simp only [product, List.flatMap_cons, shift, List.map_append] at ih ⊢
    apply (List.Perm.append_left _ ih).trans
    simp only [List.append_assoc]
    apply List.Perm.append_left
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm

/-- Away from a tie the class d splits by applying its tail factor to
the two adjacent inner summands. -/
theorem split_d_strict {p m : Terms} (h : Adjacent p m) {f : Triple}
    (hf : Adjacent f.cr (f.d ++ f.s)) {k z : ℕ}
    (he : (p ++ m).Perm (step k z true f).d) :
    p.Perm (product z (tailD k).d f.cr) := by
  apply (h.unique (hf.mul_left z (tailD k).d) _).1
  apply he.trans
  apply split_inner
  rw [Triple.all, ← List.append_assoc]
  exact List.Perm.append_right _ List.perm_append_comm

theorem split_d_tied {p m a b : Terms} (h : Adjacent p m) (ha : Adjacent a b) {f : Triple}
    (hd : f.d.Perm (a ++ b)) {k z : ℕ}
    (he : (p ++ m).Perm (step k z false f).d) :
    p.Perm (product z (tailD k).d a ++ product z (shift (2,2) (nuTerms (k-1))) f.cr) := by
  apply (h.unique ((ha.mul_left z (tailD k).d).add
    ((adjacent_nu (k-1) 2).mul_right z f.cr)) _).1
  apply he.trans
  have hu := split_inner hd z (tailD k).d
  simp only [step, Triple.get, Bool.false_eq_true, ↓reduceIte, product, blocked,
    List.flatMap_append] at hu ⊢
  apply (hu.append (List.Perm.refl _)).trans
  simp only [List.append_assoc]
  apply List.Perm.append_left
  rw [← List.append_assoc, ← List.append_assoc]
  exact List.Perm.append_right _ List.perm_append_comm

theorem split_d_single {p m : Terms} (h : Adjacent p m) {k : ℕ}
    (he : (p ++ m).Perm (singleB k).d) :
    p.Perm (shift (2,1) (nuTerms k)) :=
  (h.unique (adjacent_nu k 1) he).1

end SignatureCounts

namespace DualPart.Labels
open SignatureCounts BMSZ.Orbit

/-- A fixed label with a fixed tail class. -/
def terms (dp : DualPart) (w : PPSet) (γ : RootType) (c : TailClass) :=
  (classify (atSelection dp γ w)).get c

/-- Exactly the odd-height rectangles. -/
def oddRectangle (dp : DualPart) : Prop :=
  dp.length % 2 = 1 ∧ ∀ r ∈ dp, r = first dp

variable {dp : DualPart} {w : PPSet} {x y : ℕ} {u : Exponent}

private theorem merged (h : OrbitInput dp .Bplus) (w : PPSet) (c : TailClass) :
    (terms dp w .Bplus c ++ terms dp w .Bminus c).Perm ((recurse true dp).get c) := by
  simpa only [terms, byTail, ↓reduceIte, classify_get, List.filter_append, List.map_append]
    using prop_10_11_all_B h w c

theorem d_adjacent (dp : DualPart) (w : PPSet) :
    Adjacent (terms dp w .Bplus .DD) (terms dp w .Bminus .DD) :=
  label_d_adjacent _ _

private theorem bounds (h : OrbitInput dp .Bplus) (w : PPSet)
    (hu : u ∈ terms dp w .Bplus .DD) :
    u.1+u.2 = dp.sum+1 ∧ signatureMin dp+2 ≤ u.1 ∧ signatureMin dp+1 ≤ u.2 := by
  have hh := (recurse_bands (b := true) h (.inl rfl)).d
  have hh' : Band ((recurse true dp).get .DD) (dp.sum+1)
      (signatureMin dp+1) (signatureMin dp+1) := hh
  obtain ⟨p,q⟩ := u
  have ha := (hh' _).mp ((merged h w .DD).mem_iff.mp (List.mem_append.mpr (.inl hu)))
  cases p with
  | zero => dsimp only at ha; omega
  | succ p =>
    have hb := (hh' _).mp ((merged h w .DD).mem_iff.mp (List.mem_append.mpr
      (.inr (((d_adjacent dp w).mem_next p q).mp hu))))
    dsimp only at ha hb ⊢
    omega

private theorem rect_step (x y : ℕ) (dp : DualPart) :
    oddRectangle (x :: y :: dp) ↔ x = y ∧ first dp = y ∧ oddRectangle dp := by
  cases dp with
  | nil => simp [oddRectangle]
  | cons a l =>
    simp only [oddRectangle, List.length_cons, List.forall_mem_cons, first_cons]
    have he : (l.length+1+1+1)%2 = (l.length+1)%2 := by omega
    rw [he]
    grind

end DualPart.Labels

namespace DualPart.Labels
open SignatureCounts BMSZ.Orbit

variable {dp : DualPart} {w : PPSet} {x y : ℕ} {u : Exponent}

/-- A tail with two or more possible consecutive first exponents fills
all the gaps between the two adjacent label distributions. -/
private theorem cover {k z : ℕ} (h : OrbitInput dp .Bplus) (w : PPSet) (hk : 2 ≤ k)
    (hn : 2*signatureMin dp+2 ≤ dp.sum+1)
    (hu : u.1+u.2 = 2*z+2*k+(dp.sum+1))
    (hp : z+signatureMin dp+3 ≤ u.1) (hq : z+signatureMin dp+2 ≤ u.2) :
    u ∈ product z (tailD k).d (terms dp w .Bplus .DD) := by
  let l := signatureMin dp
  let n := dp.sum + 1
  let i := min (n-l-1) (u.1-z-2)
  have hi : l+1 ≤ i ∧ i+l+1 ≤ n ∧ z+i+2 ≤ u.1 ∧ u.1 ≤ z+i+2*k-1 := by
    dsimp only [i,l,n]
    omega
  have hh : Band ((recurse true dp).get .DD) n (l+1) (l+1) :=
    (recurse_bands (b := true) h (.inl rfl)).d
  have hm := (merged h w .DD).mem_iff.mpr ((hh (i,n-i)).mpr
    ⟨by dsimp only; omega,hi.1,by dsimp only; omega⟩)
  have ha : ∃ j, (j,n-j) ∈ terms dp w .Bplus .DD ∧ i ≤ j ∧ j ≤ i+1 := by
    rcases List.mem_append.mp hm with h₁|h₂
    · exact ⟨i,h₁,le_rfl,by omega⟩
    · have he : n-i = (n-(i+1))+1 := by omega
      rw [he] at h₂
      exact ⟨i+1, ((d_adjacent dp w).mem_next _ _).mpr h₂, by omega, le_rfl⟩
  obtain ⟨j,hj,h₁,h₂⟩ := ha
  let v := u.1-z-j
  have hv : 0 < v ∧ v < 2*k := by dsimp only [v]; omega
  have ht : (v,2*k-v) ∈ (tailD k).d :=
    (mem_tailD .DD _ _).mpr (by simp only [Range]; omega)
  exact List.mem_flatMap.mpr ⟨_,ht,List.mem_map.mpr ⟨_,hj,
    by apply Prod.ext <;> dsimp only [v,n] <;> unfold n at * <;> omega⟩⟩

private theorem rect_tie (h : OrbitInput (x :: y :: dp) .Bplus) (w : PPSet)
    (hs : y = first dp) (he : x = y) :
    (terms (x :: y :: dp) w .Bplus .DD).Perm
      (shift (y,y) (terms dp w .Bplus .DD)) := by
  have hi := bd_rest (b := true) h
  have hh := merged h w .DD
  subst x
  rw [recurse_pair] at hh
  simp only [← hs, lt_self_iff_false, decide_false, Nat.sub_self, Nat.zero_div] at hh
  have hp := split_d_tied (d_adjacent _ _) (d_adjacent dp w) (merged hi w .DD).symm hh
  have hn := h.tail.head_pos
  simpa [tailD, product, nuTerms, shift, show y-1+1 = y by omega, List.range_one] using hp

/-- For B⁺ and class d the lower endpoint rises by two. An odd-height
rectangle is the only case requiring even p. -/
theorem plus_d_iff {dp : DualPart} (h : OrbitInput dp .Bplus) (w : PPSet) (u : Exponent) :
    u ∈ terms dp w .Bplus .DD ↔ u.1+u.2 = dp.sum+1 ∧
      signatureMin dp+2 ≤ u.1 ∧ signatureMin dp+1 ≤ u.2 ∧
      (oddRectangle dp → u.1 % 2 = 0) := by
  match dp with
  | [] =>
    have he := split_d_single (k := 0) (d_adjacent [] w) (merged h w .DD)
    rw [he.mem_iff, mem_shift_nu]
    simp [signatureMin, oddRectangle]
    omega
  | [x] =>
    have he := split_d_single (k := x/2) (d_adjacent [x] w) (merged h w .DD)
    have hx : x%2 = 0 := h.head_mod
    rw [he.mem_iff, mem_shift_nu]
    simp [signatureMin, oddRectangle]
    omega
  | x :: y :: l =>
    have hi := bd_rest (b := true) h
    have hh := merged h w .DD
    rw [recurse_pair] at hh
    have hx : x%2 = 0 := h.head_mod
    have hy : y%2 = 0 := h.tail.head_mod
    have hn := h.tail.head_pos
    have hl := h.head_ge
    have ht : first l ≤ y := by
      cases l
      · exact Nat.zero_le _
      · exact h.tail.head_ge
    rw [rect_step, signatureMin, List.sum_cons, List.sum_cons]
    by_cases hs : first l < y
    · rw [decide_eq_true hs] at hh
      have hr := byTail_adjacent (b := true) hi
        (Finset.mem_powerset.mpr (Finset.empty_subset _)) (.inl rfl)
      have hp := (prop_10_11_all_B hi ∅ .RC)
      have hd := (prop_10_11_all_B hi ∅ .DD).append (prop_10_11_all_B hi ∅ .SS)
      have he := split_d_strict (d_adjacent _ _) (hr.congr hp hd) hh
      have hb := recurse_bands (b := true) hi (.inl rfl)
      have hk : 0 < sGap l := by unfold sGap; omega
      have hu : 2*signatureMin l+sGap l ≤ l.sum+1 := hb.bound
      have hc : Band (recurse true l).cr (l.sum+1) (signatureMin l+1) (signatureMin l) := hb.cr
      have hd' : Band (tailD ((x-y)/2+1)).d (2*((x-y)/2+1)) 1 1 := by
        intro v
        change v ∈ (tailD _).get .DD ↔ _
        rw [mem_tailD]; simp only [Range]; omega
      rw [he.mem_iff, hd'.mem_product hc, ite_eq_left hs]
      omega
    · have hs' : y = first l := by omega
      rw [ite_eq_right hs]
      by_cases he : x = y
      · rw [(rect_tie h w hs' he).mem_iff, shift, List.mem_map]
        simp only [plus_d_iff hi w, Prod.ext_iff]
        constructor
        · rintro ⟨v,hv,hu⟩
          by_cases hr : oddRectangle l <;> simp only [hr, he, hs'.symm, true_and,
            true_implies, false_implies, and_true] at hv ⊢ <;> omega
        · intro hu
          refine ⟨(u.1-y,u.2-y), ?_⟩
          by_cases hr : oddRectangle l <;> simp only [hr, he, hs'.symm, true_and,
            true_implies, false_implies, and_true] at hu ⊢ <;> omega
      · rw [decide_eq_false hs] at hh
        have hp := split_d_tied (d_adjacent _ _) (d_adjacent l w) (merged hi w .DD).symm hh
        constructor
        · intro hu
          have ha := bounds h w hu
          rw [signatureMin, ite_eq_right hs, List.sum_cons, List.sum_cons] at ha
          omega
        · intro hu
          have hl' : l ≠ [] := by
            intro hc
            rw [hc, first_nil] at hs'
            omega
          have ht : 0 < (recurse true l).d.length := recurse_tail_positive hi hl' .DD
          obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp ht)
          have hb := ((recurse_bands hi (.inl rfl)).d v).mp hv
          change v.1+v.2 = l.sum+1 ∧ _ at hb
          rw [hp.mem_iff]
          exact List.mem_append.mpr (.inl (cover hi w (by omega) (by omega) (by omega)
            (by omega) (by omega)))

end DualPart.Labels

namespace DualPart.Labels
open SignatureCounts

variable {dp : DualPart} {w : PPSet} {u : Exponent}

/-- The extra B⁺ symbol is always strictly larger than s. -/
theorem plus_s_empty (dp : DualPart) (w : PPSet) : terms dp w .Bplus .SS = [] := by
  rw [terms, ← part_terms]
  suffices part (atSelection dp .Bplus w) .SS = [] by rw [this, List.map_nil]
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro τ ht
  obtain ⟨ht', hc⟩ := mem_part.mp ht
  have hg := ((mem_atSelection ..).mp ht').1
  have hm : τ.tailExtraB ∈ τ.paperTailSymbols := by simp [PBP.paperTailSymbols, hg]
  have hl : 1 < τ.tailExtraB.layerOrd := by
    unfold PBP.tailExtraB
    dsimp only
    split
    · simp [DRCSymbol.layerOrd]
    · next hc =>
      cases he : τ.Q.paint (τ.P.shape.colLen 0-1) 0 <;>
        simp [he, DRCSymbol.layerOrd] at hc ⊢
  unfold tailClass PBP.paperTailSymbol at hc
  cases he : τ.paperTailSymbols.argmax DRCSymbol.layerOrd with
  | none => simp [he] at hc
  | some a =>
    have hu := List.le_of_mem_argmax (f := DRCSymbol.layerOrd) (m := a) hm he
    have hz : a.layerOrd ≤ 1 := by cases a <;> simp [he, DRCSymbol.layerOrd] at hc ⊢
    exact hl.not_ge (hu.trans hz)

theorem minus_s_iff (h : OrbitInput dp .Bplus) (w : PPSet) (u : Exponent) :
    u ∈ terms dp w .Bminus .SS ↔ u.1+u.2 = dp.sum+1 ∧
      signatureMin dp ≤ u.1 ∧ signatureMin dp+sGap dp ≤ u.2 := by
  have he := merged h w .SS
  rw [plus_s_empty, List.nil_append] at he
  rw [he.mem_iff]
  exact (recurse_bands (b := true) h (.inl rfl)).s u

theorem minus_d_iff (h : OrbitInput dp .Bplus) (w : PPSet) (u : Exponent) :
    u ∈ terms dp w .Bminus .DD ↔ u.1+u.2 = dp.sum+1 ∧
      signatureMin dp+1 ≤ u.1 ∧ signatureMin dp+2 ≤ u.2 ∧
      (oddRectangle dp → u.1 % 2 = 1) := by
  obtain ⟨i, _|j⟩ := u
  · rw [← List.count_pos_iff]
    have he := (d_adjacent dp w).right_zero i
    rw [coeff] at he
    simp [he]
  · rw [← (d_adjacent dp w).mem_next, plus_d_iff h]
    by_cases hr : oddRectangle dp <;> simp [hr] <;> omega

/-- The minus rc distribution is exactly the plus d distribution. -/
theorem minus_cr_eq_plus_d (h : OrbitInput dp .Bplus) (hw : w ∈ selections dp .Bplus) :
    (terms dp w .Bminus .RC).Perm (terms dp w .Bplus .DD) := by
  have ht := (all_terms (atSelection dp .Bplus w)).symm.trans (label_split h hw).1
  have he : (terms dp w .Bplus .RC ++ terms dp w .Bminus .RC).Perm (byTail dp true w).cr :=
    (merged h w .RC).trans (prop_10_11_all_B h w .RC).symm
  have ha : ((terms dp w .Bplus .DD ++ terms dp w .Bplus .RC) ++
      terms dp w .Bplus .SS).Perm (terms dp w .Bplus .RC ++ terms dp w .Bminus .RC) :=
    ht.trans he.symm
  rw [plus_s_empty, List.append_nil] at ha
  exact List.perm_iff_count.mpr fun u ↦ by
    have hc := ha.count_eq u
    simp only [List.count_append] at hc
    omega

theorem minus_cr_iff (h : OrbitInput dp .Bplus) (hw : w ∈ selections dp .Bplus)
    (u : Exponent) :
    u ∈ terms dp w .Bminus .RC ↔ u.1+u.2 = dp.sum+1 ∧
      signatureMin dp+2 ≤ u.1 ∧ signatureMin dp+1 ≤ u.2 ∧
      (oddRectangle dp → u.1 % 2 = 0) := by
  rw [(minus_cr_eq_plus_d h hw).mem_iff, plus_d_iff h]

theorem plus_cr_relation (h : OrbitInput dp .Bplus) (hw : w ∈ selections dp .Bplus) :
    Adjacent (terms dp w .Bplus .RC) (terms dp w .Bplus .DD ++ terms dp w .Bminus .SS) := by
  have ht := (label_adjacent dp w).congr (all_terms _) (all_terms _)
  change Adjacent ((terms dp w .Bplus .DD ++ terms dp w .Bplus .RC) ++ terms dp w .Bplus .SS)
    ((terms dp w .Bminus .DD ++ terms dp w .Bminus .RC) ++ terms dp w .Bminus .SS) at ht
  rw [plus_s_empty, List.append_nil, List.append_assoc] at ht
  apply Adjacent.congr _ (List.Perm.refl _) ((minus_cr_eq_plus_d h hw).append (List.Perm.refl _))
  have hd := d_adjacent dp w
  simp only [Adjacent, shift, List.map_append] at ht hd ⊢
  apply List.perm_iff_count.mpr
  intro u
  have hc := ht.count_eq u
  rw [List.count_append, List.count_append, hd.count_eq] at hc
  exact Nat.add_left_cancel hc

/-- Read the two possible sources for an rc term at the plus label. -/
theorem plus_cr_iff (h : OrbitInput dp .Bplus) (hw : w ∈ selections dp .Bplus)
    (u : Exponent) :
    u ∈ terms dp w .Bplus .RC ↔ u.1+u.2 = dp.sum+1 ∧
      ((signatureMin dp+3 ≤ u.1 ∧ signatureMin dp ≤ u.2 ∧
        (oddRectangle dp → u.1 % 2 = 1)) ∨
       (signatureMin dp+1 ≤ u.1 ∧ signatureMin dp+sGap dp ≤ u.2+1)) := by
  obtain ⟨_|i,j⟩ := u
  · rw [← List.count_pos_iff]
    have he := (plus_cr_relation h hw).left_zero j
    rw [coeff] at he
    simp [he]
  · rw [(plus_cr_relation h hw).mem_next, List.mem_append, plus_d_iff h, minus_s_iff h]
    by_cases hr : oddRectangle dp <;> simp [hr] <;> omega

end DualPart.Labels

namespace DualPart.Labels
open SignatureCounts BMSZ.Orbit

variable {dp : DualPart} {w : PPSet} {x y : ℕ}

/-- For two or more rows the s interval spans at least two adjacent signatures. -/
private theorem s_width (h : OrbitInput (x :: y :: dp) .Bplus) :
    2*signatureMin (x :: y :: dp)+sGap (x :: y :: dp)+1 ≤ (x :: y :: dp).sum+1 := by
  have hp := h.tail.head_pos
  have hl := h.head_ge
  by_cases hn : dp = []
  · subst dp
    simp [signatureMin, sGap, hp]
    omega
  · have hi := bd_rest (b := true) h
    have ht : 0 < (recurse true dp).d.length := recurse_tail_positive hi hn .DD
    obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp ht)
    have hb := ((recurse_bands hi (.inl rfl)).d v).mp hv
    change v.1+v.2 = dp.sum+1 ∧ _ at hb
    simp only [signatureMin, sGap, first_cons, second_cons, List.tail_cons, List.sum_cons]
    by_cases hc : first dp < y <;> simp only [hc, ↓reduceIte] <;> omega

/-- The apparent two intervals for rc at the plus label fill a single
interval. The only parity restriction is for one row. -/
theorem plus_cr_support (h : OrbitInput dp .Bplus) (hw : w ∈ selections dp .Bplus)
    (u : Exponent) :
    u ∈ terms dp w .Bplus .RC ↔ u.1+u.2 = dp.sum+1 ∧
      signatureMin dp+1 ≤ u.1 ∧ signatureMin dp ≤ u.2 ∧
      (dp.length = 1 → u.1 % 2 = 1) := by
  rw [plus_cr_iff h hw]
  match dp with
  | [] => simp [sGap, signatureMin, oddRectangle]; omega
  | [x] => simp [sGap, signatureMin, oddRectangle]; omega
  | x :: y :: l =>
    have hs := s_width h
    have hl : (x :: y :: l).length ≠ 1 := by simp
    have hg : 0 < sGap (x :: y :: l) := by unfold sGap; omega
    by_cases he : oddRectangle (x :: y :: l)
    · have ha := (rect_step _ _ _).mp he
      have ht : sGap (x :: y :: l) = 1 := by simp [sGap, ha.1, ha.2.1]
      simp only [hl, false_implies, ht, and_true]
      omega
    · simp only [hl, he, false_implies, and_true]
      omega

/-- Each of the label support tests gives nonemptiness of the actual
finite set on the selected shapes. -/
theorem fibre_nonempty_iff (dp : DualPart) (w : PPSet) (γ : RootType) (c : TailClass)
    (u : Exponent) :
    (Finset.univ.filter fun t : Paintings dp γ w ↦
      t.val.signature = u ∧ tailClass t.val = c).Nonempty ↔ u ∈ terms dp w γ c := by
  rw [← Finset.card_pos, ← tail_coeff, coeff, List.count_pos_iff]
  rfl

end DualPart.Labels
