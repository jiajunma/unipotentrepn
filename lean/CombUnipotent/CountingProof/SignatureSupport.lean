import CombUnipotent.CountingProof.CMPrimitiveIteration
import CombUnipotent.CountingProof.OrdinaryCount

/-!
# Exact support of the signature polynomials of Counting Proposition 10.11

Along a fixed total degree the three classes have interval supports.
Type B includes both labels, as in the definition of the polynomials.
-/

namespace SignatureCounts

/-- The diagonal of degree n, cut by lower bounds on both coordinates. -/
def Band (f : Terms) (n p q : ℕ) : Prop :=
  ∀ u : Exponent, u ∈ f ↔ u.1 + u.2 = n ∧ p ≤ u.1 ∧ q ≤ u.2

variable {l r : Terms} {m n a b c d k z : ℕ}

/-- Product of any two bands, allowing an empty factor. -/
theorem Band.mem_product (hl : Band l m a b) (hr : Band r n c d) (z : ℕ) (u : Exponent) :
    u ∈ product z l r ↔ a+b ≤ m ∧ c+d ≤ n ∧ u.1+u.2 = 2*z+m+n ∧
      z+a+c ≤ u.1 ∧ z+b+d ≤ u.2 := by
  simp only [product, shift, List.mem_flatMap, List.mem_map, hl _, hr _, Prod.ext_iff]
  constructor
  · rintro ⟨v,hv,w,hw,he⟩
    omega
  · intro h
    let i := min (m-b) (u.1-z-c)
    refine ⟨(i,m-i),?_,(u.1-z-i,n-(u.1-z-i)),?_,?_⟩ <;>
      dsimp only [i] <;> omega

theorem Band.mul (hl : Band l m a b) (hr : Band r n c d) (z : ℕ)
    (hm : a+b ≤ m) (hn : c+d ≤ n) :
    Band (product z l r) (2*z+m+n) (z+a+c) (z+b+d) := by
  intro u
  simp only [hl.mem_product hr, hm, hn, true_and]

/-- Bounds in terms of the common minimum t and the extra negative
coordinate e for the s class. -/
structure Bands (f : Triple) (n t e : ℕ) : Prop where
  d : Band f.d n (t+1) (t+1)
  cr : Band f.cr n (t+1) t
  s : Band f.s n t (t+e)
  bound : 2*t+e ≤ n

variable {t e : ℕ} {f : Triple}

theorem Bands.all (h : Bands f n t e) : Band f.all n t t := by
  intro u
  simp only [Triple.all, List.mem_append, h.d u, h.cr u, h.s u]
  have := h.bound
  omega

theorem Bands.single (k : ℕ) : Bands (singleB k) (2*k+1) 0 (2*k+1) := by
  constructor
  · intro u
    rw [show (singleB k).d = (singleB k).get .DD by rfl, mem_singleB]
    simp only [Range]
    omega
  · intro u
    rw [show (singleB k).cr = (singleB k).get .RC by rfl, mem_singleB]
    simp only [Range]
    omega
  · intro u
    rw [show (singleB k).s = (singleB k).get .SS by rfl, mem_singleB]
    simp only [Range]
    omega
  · omega

private theorem band_d (k : ℕ) : Band ((tailD k).get .DD) (2*k) 1 1 := by
  intro u
  rw [mem_tailD]
  simp only [Range]
  omega

private theorem band_cr (k : ℕ) : Band ((tailD k).get .RC) (2*k) 1 0 := by
  intro u
  rw [mem_tailD]
  simp only [Range]
  omega

private theorem band_s (k : ℕ) : Band ((tailD k).get .SS) (2*k) 0 (2*k) := by
  intro u
  rw [mem_tailD]
  simp only [Range]
  omega

/-- A strict drop admits every inner term, including the empty D diagram. -/
theorem bands_strict (hk : 0 < k) (z : ℕ) (ha : Band f.all n t t) (hn : 2*t ≤ n) :
    Bands (step k z true f) (2*z+2*k+n) (z+t) (2*k) := by
  constructor
  · intro u
    rw [show (step k z true f).d = product z ((tailD k).get .DD) f.all by rfl,
      (band_d k).mem_product ha]
    omega
  · intro u
    rw [show (step k z true f).cr = product z ((tailD k).get .RC) f.all by rfl,
      (band_cr k).mem_product ha]
    omega
  · intro u
    rw [show (step k z true f).s = product z ((tailD k).get .SS) f.all by rfl,
      (band_s k).mem_product ha]
    omega
  · omega

/-- At a tie the blocked d factor may be empty. The unrestricted product
already covers its entire potential interval. -/
theorem bands_tied (hk : 0 < k) (z : ℕ) (h : Bands f n t e) (hn : 2*t+2 ≤ n) :
    Bands (step k z false f) (2*z+2*k+n) (z+t+1) (2*k-1) := by
  have hd : Band ((blocked k).get .DD) (2*k) 1 2 := by
    intro u
    simp [mem_blocked _ _ hk, mem_tailD, HasSC, Range]
    omega
  have hr : Band ((blocked k).get .RC) (2*k) 1 1 := by
    intro u
    simp [mem_blocked _ _ hk, mem_tailD, HasSC, Range]
    omega
  have hs : Band ((blocked k).get .SS) (2*k) 0 (2*k) := band_s k
  constructor
  · intro u
    change u ∈ (step k z false f).get .DD ↔ _
    rw [step_get, ite_eq_right (by decide), List.mem_append,
      (band_d k).mem_product h.d, hd.mem_product h.cr]
    omega
  · intro u
    change u ∈ (step k z false f).get .RC ↔ _
    rw [step_get, ite_eq_right (by decide), List.mem_append,
      (band_cr k).mem_product h.d, hr.mem_product h.cr]
    omega
  · intro u
    change u ∈ (step k z false f).get .SS ↔ _
    rw [step_get, ite_eq_right (by decide), List.mem_append,
      (band_s k).mem_product h.d, hs.mem_product h.cr]
    omega
  · omega

end SignatureCounts

namespace DualPart
open BMSZ.Orbit SignatureCounts

/-- Minimum of either coordinate, summing the contributions of the even rows. -/
def signatureMin : DualPart → ℕ
  | [] | [_] => 0
  | _ :: y :: l => y-1 + signatureMin l + (if first l < y then 0 else 1)

/-- Extra lower bound on q in the s class. Rows past the last one are zero. -/
def sGap (dp : DualPart) : ℕ :=
  first dp - second dp + 1 + (if first dp.tail.tail < second dp then 1 else 0)

variable {dp : DualPart} {b : Bool} {w : PPSet} {x y : ℕ}

private theorem dim_step (h : OrbitInput (x :: y :: dp) (bdLabel b)) :
    orbitDim (x :: y :: dp) (bdLabel b) =
      2*(y-1)+2*((x-y)/2+1)+orbitDim dp (bdLabel b) := by
  have hp := h.tail.head_pos
  have hl := h.head_ge
  have hx := h.head_mod
  have hy := h.tail.head_mod
  cases b <;>
    simp [RootType.dualDescent, bdLabel, oddRows, orbitDim] at hx hy ⊢ <;> omega

/-- All three intervals at once. Only empty D requires a separate initial condition. -/
theorem recurse_bands {dp : DualPart} (h : OrbitInput dp (bdLabel b))
    (hb : b = true ∨ dp ≠ []) :
    Bands (recurse b dp) (orbitDim dp (bdLabel b)) (signatureMin dp) (sGap dp) := by
  match dp with
  | [] =>
    have he : b = true := hb.resolve_right (by simp)
    subst b
    exact Bands.single 0
  | [x] =>
    have he : b = true := by
      cases b
      · have hn := h.length_D rfl
        simp at hn
      · rfl
    subst b
    have hx : x % 2 = 0 := h.head_mod
    have he : 2*(x/2)+1 = x+1 := by omega
    simpa [recurse, orbitDim, bdLabel, signatureMin, sGap, he] using Bands.single (x/2)
  | x :: y :: l =>
    have hh := bd_rest h
    have hk := Nat.succ_pos ((x-y)/2)
    have hl := h.head_ge
    have hx := h.head_mod
    have hy := h.tail.head_mod
    have he : 2*((x-y)/2+1) = x-y+2 := by
      cases b <;> simp [RootType.dualDescent, bdLabel, oddRows] at hx hy <;> omega
    rw [dim_step h, recurse_pair, signatureMin]
    by_cases hs : first l < y
    · have hi : Band (recurse b l).all (orbitDim l (bdLabel b)) (signatureMin l)
          (signatureMin l) ∧ 2*signatureMin l ≤ orbitDim l (bdLabel b) := by
        by_cases hd : b = true ∨ l ≠ []
        · have hr := recurse_bands hh hd
          have := hr.bound
          exact ⟨hr.all,by omega⟩
        · simp at hd
          obtain ⟨rfl,rfl⟩ := hd
          constructor
          · intro u
            simp [recurse, Triple.all, orbitDim, bdLabel, signatureMin, Prod.ext_iff]
          · decide
      rw [decide_eq_true hs, ite_eq_left hs, Nat.add_zero]
      have hg : sGap (x :: y :: l) = 2*((x-y)/2+1) := by simp [sGap, hs, he]
      rw [hg]
      exact bands_strict hk _ hi.1 hi.2
    · have hn : l ≠ [] := by
        intro hc
        subst l
        exact hs h.tail.head_pos
      have hi := recurse_bands hh (.inr hn)
      have hp : 0 < (recurse b l).d.length := recurse_tail_positive hh hn .DD
      obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp hp)
      have hd := (hi.d u).mp hu
      have hg : sGap (x :: y :: l) = 2*((x-y)/2+1)-1 := by simp [sGap, hs, he]
      rw [decide_eq_false hs, ite_eq_right hs, hg]
      exact bands_tied hk _ hi (by omega)

theorem recurse_all_band (h : OrbitInput dp (bdLabel b)) :
    Band (recurse b dp).all (orbitDim dp (bdLabel b)) (signatureMin dp) (signatureMin dp) := by
  by_cases hd : b = true ∨ dp ≠ []
  · exact (recurse_bands h hd).all
  · simp at hd
    obtain ⟨rfl,rfl⟩ := hd
    intro u
    simp [recurse, Triple.all, orbitDim, bdLabel, signatureMin, Prod.ext_iff]

end DualPart

namespace DualPart
open BMSZ.Orbit SignatureCounts

variable {dp : DualPart} {b : Bool} {w : PPSet}

/-- Closed form of the lower endpoint. The terminal drop to zero in
nonempty D is strict but has odd size, so it contributes one extra unit. -/
theorem signatureMin_eq {dp : DualPart} (h : OrbitInput dp (bdLabel b)) :
    signatureMin dp + (primitivePairs dp (bdLabel b)).card +
      (if b = false ∧ dp ≠ [] then 1 else 0) = Iteration.evenRowSum dp := by
  match dp with
  | [] => simp [signatureMin, Iteration.evenRowSum, primitivePairs, h.regular]
  | [x] =>
    have he : primitivePairs [x] (bdLabel b) = ∅ := by
      ext i
      rw [mem_primitivePairs]
      cases b <;> simp [bdLabel, RootType.pairStart, row, h.regular, List.getD]
    have hb : b = true := by
      cases b
      · have hn := h.length_D rfl
        simp at hn
      · rfl
    rw [he]
    simp [signatureMin, Iteration.evenRowSum, hb]
  | x :: y :: l =>
    have hi := signatureMin_eq (bd_rest h)
    have hp := h.tail.head_pos
    have ht := mem_primitivePairs_of_goodParity h.parity 0
    have hr := h.regular
    rw [signatureMin, Iteration.evenRowSum, Iteration.primitive_card_step h]
    cases l with
    | nil =>
      cases b <;> simp [bdLabel, RootType.pairStart, row, hr, oddRows, hp] at ht <;>
        simp [bdLabel, ht, hp] at hi ⊢ <;> omega
    | cons a l =>
      have ha := h.tail.tail.head_pos
      cases b <;> simp [bdLabel, RootType.pairStart, row, hr, oddRows, ha] at ht <;>
        by_cases hs : a < y <;> simp [bdLabel, ht, hs] at hi ⊢ <;> omega

/-- Lower bounds on p and q. Empty D contributes the formal d at (0,0). -/
def signatureBounds (dp : DualPart) (b : Bool) (s : Option TailClass) : Exponent :=
  let t := signatureMin dp
  match s with
  | none => (t,t)
  | some .DD => if b = false ∧ dp = [] then (0,0) else (t+1,t+1)
  | some .RC => (t+1,t)
  | some .SS => (t,t+sGap dp)

/-- A complete interval at fixed total degree on every selected shape. -/
theorem byTail_band (h : OrbitInput dp (bdLabel b)) (hw : w ∈ selections dp (bdLabel b))
    (s : Option TailClass) :
    Band ((byTail dp b w).seriesAt s) (orbitDim dp (bdLabel b))
      (signatureBounds dp b s).1 (signatureBounds dp b s).2 := by
  intro u
  cases s with
  | none =>
    rw [Triple.seriesAt, (byTail_recurse_all h hw).mem_iff]
    exact recurse_all_band h u
  | some c =>
    rw [Triple.seriesAt, (prop_10_11_all h hw c).mem_iff]
    by_cases hb : b = true ∨ dp ≠ []
    · have hi := recurse_bands h hb
      have hn : ¬(b = false ∧ dp = []) := by cases b <;> simp_all
      cases c
      · simp only [signatureBounds, ite_eq_right hn]
        exact hi.d u
      · exact hi.cr u
      · exact hi.s u
    · simp at hb
      obtain ⟨rfl,rfl⟩ := hb
      cases c <;>
        simp [signatureBounds, sGap, signatureMin, orbitDim, bdLabel, recurse, Triple.get,
          Prod.ext_iff]
      omega

theorem ordered_nonempty_iff (h : OrbitInput dp (bdLabel b)) (hw : w ∈ selections dp (bdLabel b))
    (s : Option TailClass) (u : Exponent) :
    (orderedPaintings dp b w s u).Nonempty ↔
      u.1+u.2 = orbitDim dp (bdLabel b) ∧
      (signatureBounds dp b s).1 ≤ u.1 ∧ (signatureBounds dp b s).2 ≤ u.2 := by
  rw [← Finset.card_pos, ← byTail_card, coeff, List.count_pos_iff]
  exact byTail_band h hw s u

theorem bd_signature_iff (h : OrbitInput dp (bdLabel b)) (hw : w ∈ selections dp (bdLabel b))
    (u : Exponent) :
    0 < coeff (if b then termsB dp w else signatureTerms dp .D w) u ↔
      u.1+u.2 = orbitDim dp (bdLabel b) ∧ signatureMin dp ≤ min u.1 u.2 := by
  have hm : (bdList dp b w).map PBP.signature =
      if b then termsB dp w else signatureTerms dp .D w := by
    cases b <;> simp [bdList, termsB, signatureTerms]
  rw [← hm, coeff, List.count_pos_iff, (byTail_recovers h hw).all.mem_iff, le_min_iff]
  exact recurse_all_band h u

end DualPart

namespace BMSZ.Counting
open DualPart SignatureCounts

theorem bdCount_positive_iff {dp : DualPart} {b : Bool} (h : OrbitInput dp (bdLabel b))
    (u : Exponent) :
    0 < bdCount b dp u ↔
      u.1+u.2 = orbitDim dp (bdLabel b) ∧ signatureMin dp ≤ min u.1 u.2 := by
  have hw : ∅ ∈ selections dp (bdLabel b) := Finset.mem_powerset.mpr (Finset.empty_subset _)
  rw [← bdCount_eq h hw, bd_signature_iff h hw]

end BMSZ.Counting
