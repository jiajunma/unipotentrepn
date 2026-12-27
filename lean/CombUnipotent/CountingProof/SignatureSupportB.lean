import CombUnipotent.CountingProof.SignatureSupport

/-!
# The two B labels and the relation q F_rc = p (F_d + F_s)

The local tail factors satisfy the relation even at a tie. It determines
a unique splitting of the total polynomial into two summands related by
a change of label.
-/

namespace SignatureCounts

/-- Multiplication of the first polynomial by q and the second by p gives
the same polynomial, with all multiplicities. -/
def Adjacent (l r : Terms) : Prop := (shift (0,1) l).Perm (shift (1,0) r)

variable {l r l' r' : Terms}

theorem Adjacent.congr (h : Adjacent l r) (hl : l.Perm l') (hr : r.Perm r') :
    Adjacent l' r' :=
  (hl.symm.map _).trans ((show List.Perm _ _ from h).trans (hr.map _))

theorem Adjacent.add (h : Adjacent l r) (h' : Adjacent l' r') :
    Adjacent (l ++ l') (r ++ r') := by
  simp only [Adjacent, shift, List.map_append] at *
  exact h.append h'

private theorem shift_product_left (u : Exponent) (z : ℕ) (l r : Terms) :
    shift u (product z l r) = product z (shift u l) r := by
  simp only [product, shift, List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def,
    Nat.add_left_comm, Nat.add_comm]

private theorem shift_product_right (u : Exponent) (z : ℕ) (l r : Terms) :
    shift u (product z l r) = product z l (shift u r) := by
  simp only [product, shift, List.map_flatMap, List.map_map, Function.comp_def,
    Nat.add_left_comm, Nat.add_comm]

theorem Adjacent.mul_right (h : Adjacent l r) (z : ℕ) (t : Terms) :
    Adjacent (product z l t) (product z r t) := by
  rw [Adjacent, shift_product_left, shift_product_left, product, product]
  exact (show List.Perm _ _ from h).flatMap_right _

theorem Adjacent.mul_left (h : Adjacent l r) (z : ℕ) (t : Terms) :
    Adjacent (product z t l) (product z t r) := by
  rw [Adjacent, shift_product_right, shift_product_right]
  exact product_perm h _ _

theorem Adjacent.left_zero (h : Adjacent l r) (j : ℕ) : coeff l (0,j) = 0 := by
  have he : coeff (shift (0,1) l) (0,j+1) = coeff (shift (1,0) r) (0,j+1) :=
    (show List.Perm _ _ from h).count_eq _
  simpa [coeff_shift] using he

theorem Adjacent.next (h : Adjacent l r) (i j : ℕ) :
    coeff l (i+1,j) = coeff r (i,j+1) := by
  have he : coeff (shift (0,1) l) (i+1,j+1) = coeff (shift (1,0) r) (i+1,j+1) :=
    (show List.Perm _ _ from h).count_eq _
  simpa [coeff_shift] using he

theorem Adjacent.unique (h : Adjacent l r) (h' : Adjacent l' r')
    (hs : (l ++ r).Perm (l' ++ r')) : l.Perm l' ∧ r.Perm r' := by
  have ha (i j : ℕ) : coeff l (i,j) = coeff l' (i,j) ∧ coeff r (i,j) = coeff r' (i,j) := by
    have he : coeff l (i,j) + coeff r (i,j) = coeff l' (i,j) + coeff r' (i,j) := by
      simpa only [coeff, List.count_append] using hs.count_eq (i,j)
    induction i generalizing j with
    | zero =>
      rw [h.left_zero, h'.left_zero] at he ⊢
      omega
    | succ i ih =>
      rw [h.next, h'.next] at he ⊢
      have ht := ih (j+1) (by simpa only [coeff, List.count_append] using hs.count_eq (i,j+1))
      omega
  exact ⟨List.perm_iff_count.mpr fun u ↦ (ha u.1 u.2).1,
    List.perm_iff_count.mpr fun u ↦ (ha u.1 u.2).2⟩

private theorem shift_twice (a b c d : ℕ) (t : Terms) :
    shift (a,b) (shift (c,d) t) = shift (a+c,b+d) t := by
  simp [shift, Function.comp_def, add_assoc]

private theorem nu_step (k : ℕ) : nuTerms (k+1) = (0,2*k) :: shift (2,0) (nuTerms k) := by
  apply List.ext_getElem
  · simp [shift, nuTerms]
  · intro i hi hj
    cases i <;> simp [shift, nuTerms, Prod.ext_iff]
    omega

private theorem shift_append (u : Exponent) (l r : Terms) :
    shift u (l ++ r) = shift u l ++ shift u r := List.map_append

private theorem shift_single (a b c d : ℕ) :
    shift (a,b) [(c,d)] = [(a+c,b+d)] := rfl

private theorem adjacent_column (a k : ℕ) :
    shift (1,a) (nuTerms (k+1)) = (1,a+2*k) :: shift (3,a) (nuTerms k) := by
  rw [nu_step]
  change _ :: shift _ (shift _ _) = _
  rw [shift_twice]; rfl

private theorem perm_head (x : Exponent) (l : Terms) : (x :: l).Perm (l ++ [x]) :=
  List.perm_append_comm (l₁ := [x]) (l₂ := l)

theorem adjacent_single (k : ℕ) :
    Adjacent (singleB k).cr ((singleB k).d ++ (singleB k).s) := by
  simp only [Adjacent, singleB, shift_append, shift_single, shift_twice, zero_add, add_zero,
    show 1+2 = (3 : ℕ) by rfl, show 1+1 = (2 : ℕ) by rfl]
  simp only [adjacent_column, List.cons_append,
    show 1+2*k = 2*k+1 by omega]
  exact perm_head _ _

theorem adjacent_tail (k : ℕ) :
    Adjacent (tailD (k+1)).cr ((tailD (k+1)).d ++ (tailD (k+1)).s) := by
  simp only [Adjacent, tailD, Nat.add_sub_cancel, shift_append, shift_single, shift_twice,
    zero_add, add_zero, show 1+2 = (3 : ℕ) by rfl, show 1+1 = (2 : ℕ) by rfl,
  ]
  simp only [adjacent_column, show 2+2*k = 2*(k+1) by omega, List.append_assoc]
  exact List.Perm.append_left _ (perm_head _ _)

theorem adjacent_blocked (k : ℕ) :
    Adjacent (blocked (k+1)).cr ((blocked (k+1)).d ++ (blocked (k+1)).s) := by
  simp only [Adjacent, blocked, Nat.add_sub_cancel, shift_append, shift_single, shift_twice,
    zero_add, add_zero, show 1+2 = (3 : ℕ) by rfl, show 1+1 = (2 : ℕ) by rfl,
  ]
  simp only [adjacent_column, List.cons_append, show 2+2*k = 2*(k+1) by omega]
  exact perm_head _ _

end SignatureCounts

namespace SignatureCounts

theorem adjacent_step (k z : ℕ) (strict : Bool) (f : Triple) :
    let g := step (k+1) z strict f
    Adjacent g.cr (g.d ++ g.s) := by
  have ht (l : Terms) := (adjacent_tail k).mul_right z l
  have hb := (adjacent_blocked k).mul_right z f.cr
  simp only [product, List.flatMap_append] at ht hb
  cases strict
  · apply ((ht f.d).add hb).congr (List.Perm.refl _)
    simp only [step, Bool.false_eq_true, ↓reduceIte, product, Triple.get, List.append_assoc]
    apply List.Perm.append_left
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm
  · exact ht f.all

end SignatureCounts

namespace DualPart
open SignatureCounts

variable {dp : DualPart} {b : Bool} {w : PPSet}

theorem byTail_adjacent (h : OrbitInput dp (bdLabel b)) (hw : w ∈ selections dp (bdLabel b))
    (hn : b = true ∨ dp ≠ []) :
    Adjacent (byTail dp b w).cr ((byTail dp b w).d ++ (byTail dp b w).s) := by
  have he : Adjacent (recurse b dp).cr ((recurse b dp).d ++ (recurse b dp).s) := by
    match dp with
    | [] =>
      have hb := hn.resolve_right (by simp)
      subst b
      exact adjacent_single 0
    | [x] =>
      cases b
      · have := h.length_D rfl
        simp at this
      · exact adjacent_single (x/2)
    | x :: y :: l =>
      rw [recurse_pair]
      exact adjacent_step _ _ _ _
  exact he.congr (prop_10_11_all h hw .RC).symm
    ((prop_10_11_all h hw .DD).append (prop_10_11_all h hw .SS)).symm

/-- Flip just the label, preserving the two painted diagrams. -/
def flipB (dp : DualPart) (w : PPSet) :
    Paintings dp .Bplus w ≃ Paintings dp .Bminus w where
  toFun t := ⟨t.val.swapBplusBminus (.inl t.property.1),
    by simp [PBP.swapBplusBminus, t.property.1], t.property.2⟩
  invFun t := ⟨t.val.swapBplusBminus (.inr t.property.1),
    by simp [PBP.swapBplusBminus, t.property.1], t.property.2⟩
  left_inv t := Subtype.ext (PBP.ext'' (by simp [PBP.swapBplusBminus, t.property.1]) rfl rfl)
  right_inv t := Subtype.ext (PBP.ext'' (by simp [PBP.swapBplusBminus, t.property.1]) rfl rfl)

theorem flipB_signature (t : Paintings dp .Bplus w) :
    (t.val.signature.1,1+t.val.signature.2) =
      (1+((flipB dp w) t).val.signature.1, ((flipB dp w) t).val.signature.2) := by
  have hp : ((flipB dp w) t).val.P = t.val.P := rfl
  have hq : ((flipB dp w) t).val.Q = t.val.Q := rfl
  simp [PBP.signature, t.property.1, ((flipB dp w) t).property.1, hp, hq]
  omega

theorem flipB_d (t : Paintings dp .Bplus w) :
    tailClass t.val = .DD ↔ tailClass ((flipB dp w) t).val = .DD := by
  have ht : t.val.HasTail := .inl ⟨.inl t.property.1,
    Counting.B_bound (γ := .Bplus) (.inl rfl) ((mem_atSelection ..).mpr t.property)⟩
  have hs : ((flipB dp w) t).val.HasTail :=
    .inl ⟨.inr ((flipB dp w) t).property.1, ht.resolve_right
      (by simp [t.property.1]) |>.2⟩
  rw [ht.tailClass_d, hs.tailClass_d]
  rfl

end DualPart

namespace DualPart
open SignatureCounts

variable {dp : DualPart} {w : PPSet}

private theorem shift_restricted (dp : DualPart) (γ : RootType) (w : PPSet)
    (keep : PBP → Bool) (a b : ℕ) (u : Exponent) :
    coeff (shift (a,b) (restrictedTerms dp γ w keep)) u =
      (Finset.univ.filter fun t : Paintings dp γ w ↦
        (a+t.val.signature.1,b+t.val.signature.2) = u ∧ keep t.val = true).card := by
  rw [coeff_shift, restrictedTerms_coeff]
  split
  · next he =>
    apply congrArg Finset.card
    ext t
    simp only [Finset.mem_filter, Prod.ext_iff, Finset.mem_univ, true_and]
    apply and_congr_left'
    dsimp only at he
    omega
  · next he =>
    symm
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_notMem
    intro t ht
    have hu := (Finset.mem_filter.mp ht).2.1
    rw [← hu] at he
    dsimp only at he
    omega

private theorem flipB_adjacent (dp : DualPart) (w : PPSet) (keep : PBP → Bool)
    (hk : ∀ t, keep t.val = keep ((flipB dp w) t).val) :
    Adjacent (restrictedTerms dp .Bplus w keep) (restrictedTerms dp .Bminus w keep) := by
  apply List.perm_iff_count.mpr
  intro u
  change coeff _ u = coeff _ u
  rw [shift_restricted, shift_restricted, ← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr ((flipB dp w).subtypeEquiv fun t ↦ by
    simp only [zero_add, flipB_signature t, hk t])

theorem label_adjacent (dp : DualPart) (w : PPSet) :
    Adjacent (signatureTerms dp .Bplus w) (signatureTerms dp .Bminus w) := by
  simpa [restrictedTerms, signatureTerms] using
    flipB_adjacent dp w (fun _ ↦ true) (fun _ ↦ rfl)

theorem label_d_adjacent (dp : DualPart) (w : PPSet) :
    Adjacent (classify (atSelection dp .Bplus w)).d (classify (atSelection dp .Bminus w)).d := by
  exact flipB_adjacent dp w (fun t ↦ decide (tailClass t = .DD))
    (fun t ↦ by simp only [flipB_d t])

/-- The B⁺ polynomial is precisely the rc polynomial with both labels,
and B⁻ is the sum of d and s. This is equality including multiplicities. -/
theorem label_split (h : OrbitInput dp .Bplus) (hw : w ∈ selections dp .Bplus) :
    (signatureTerms dp .Bplus w).Perm (byTail dp true w).cr ∧
      (signatureTerms dp .Bminus w).Perm ((byTail dp true w).d ++ (byTail dp true w).s) := by
  apply (label_adjacent dp w).unique (byTail_adjacent (b := true) h hw (.inl rfl))
  have he := all_terms (bdList dp true w)
  rw [← byTail_eq, bdList, ite_eq_left rfl, List.map_append] at he
  apply he.trans
  rw [Triple.all, ← List.append_assoc]
  exact List.Perm.append_right _ List.perm_append_comm

theorem label_plus_iff (h : OrbitInput dp .Bplus) (hw : w ∈ selections dp .Bplus)
    (u : Exponent) :
    0 < cardAtSignature dp .Bplus w u ↔ u.1+u.2 = dp.sum+1 ∧
      signatureMin dp < u.1 ∧ signatureMin dp ≤ u.2 := by
  rw [← signatureTerms_coeff, coeff, List.count_pos_iff, (label_split h hw).1.mem_iff]
  exact byTail_band (b := true) h hw (some .RC) u

theorem label_minus_iff (h : OrbitInput dp .Bplus) (hw : w ∈ selections dp .Bplus)
    (u : Exponent) :
    0 < cardAtSignature dp .Bminus w u ↔ u.1+u.2 = dp.sum+1 ∧
      signatureMin dp ≤ u.1 ∧ signatureMin dp < u.2 := by
  rw [← signatureTerms_coeff, coeff, List.count_pos_iff, (label_split h hw).2.mem_iff,
    List.mem_append]
  have hd := byTail_band (b := true) h hw (some .DD) u
  have hs := byTail_band (b := true) h hw (some .SS) u
  have hb := (recurse_bands (b := true) h (.inl rfl)).bound
  have hg : 0 < sGap dp := by unfold sGap; omega
  simp [Triple.seriesAt, Triple.get, signatureBounds, orbitDim, bdLabel] at hd hs hb
  rw [hd,hs]
  omega

end DualPart
