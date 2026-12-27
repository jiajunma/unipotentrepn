import CombUnipotent.CountingProof.CMPrimitive

/-!
# Iterating the printed formulas in Counting §10.6

At each two-row step every class acquires the same diagonal shift. This
permits an exact criterion for the entire recursion, allowing errors of
opposite signs at different depths to cancel.
-/

namespace DualPart.Iteration
open SignatureCounts

variable {dp : DualPart} {b : Bool} {w : PPSet} {a x y : ℕ}

/-- Use the primitive set of each successive partition in Proposition 10.11. -/
def expand (b : Bool) (z : DualPart → ℕ) : DualPart → Triple
  | [] => recurse b []
  | [x] => recurse b [x]
  | x :: y :: l =>
    step ((x-y)/2+1) (z (x :: y :: l))
      (decide (0 ∈ primitivePairs (x :: y :: l) (bdLabel b))) (expand b z l)

/-- The sum of all the diagonal shifts along the two-row descent. -/
def total (z : DualPart → ℕ) : DualPart → ℕ
  | [] | [_] => 0
  | x :: y :: l => z (x :: y :: l) + total z l

def required (l : DualPart) : ℕ := BMSZ.Orbit.second l - 1

private theorem product_shift_right (z d : ℕ) (l r : Terms) :
    product z l (shift (d,d) r) = shift (z+d,z+d) (product 0 l r) := by
  simp only [product, shift, List.map_flatMap, List.map_map, Function.comp_def, zero_add,
    Nat.add_left_comm, Nat.add_comm]

private theorem step_shift_right {f g : Triple} {d : ℕ}
    (h : ∀ s, f.seriesAt s = shift (d,d) (g.seriesAt s))
    (k z : ℕ) (strict : Bool) (s : Option TailClass) :
    (step k z strict f).seriesAt s = shift (z+d,z+d) ((step k 0 strict g).seriesAt s) := by
  have ha : f.all = shift (d,d) g.all := h none
  have hd : f.d = shift (d,d) g.d := h (some .DD)
  have hr : f.cr = shift (d,d) g.cr := h (some .RC)
  have he (c : TailClass) :
      (step k z strict f).get c = shift (z+d,z+d) ((step k 0 strict g).get c) := by
    rw [step_get, step_get]
    split
    · rw [ha, product_shift_right]
    · rw [hd, hr, product_shift_right, product_shift_right]
      exact (List.map_append ..).symm
  cases s with
  | some c => exact he c
  | none =>
    have h₁ := he .DD
    have h₂ := he .RC
    have h₃ := he .SS
    simp only [Triple.get, shift] at h₁ h₂ h₃
    simp only [Triple.seriesAt, Triple.all, h₁, h₂, h₃, shift, List.map_append]

theorem expand_shift (b : Bool) (z : DualPart → ℕ) (dp : DualPart) (s : Option TailClass) :
    (expand b z dp).seriesAt s =
      shift (total z dp, total z dp) ((expand b (fun _ ↦ 0) dp).seriesAt s) := by
  match dp with
  | [] | [_] => simp [expand, total, shift]
  | x :: y :: l =>
    rw [expand, expand, total]
    exact step_shift_right (expand_shift b z l) _ _ _ _

private theorem triple_eq {f g : Triple} (h : ∀ c, f.get c = g.get c) : f = g := by
  cases f
  cases g
  exact Triple.mk.injEq .. |>.mpr ⟨h .DD, h .RC, h .SS⟩

theorem expand_required {dp : DualPart} (h : OrbitInput dp (bdLabel b)) :
    expand b required dp = recurse b dp := by
  match dp with
  | [] | [_] => rfl
  | x :: y :: l =>
    rw [expand, expand_required (bd_rest h), recurse_pair]
    exact triple_eq fun c ↦ (step_primitive h _ _ c).symm

theorem expand_actual (h : OrbitInput dp (bdLabel b)) (hw : w ∈ selections dp (bdLabel b))
    (s : Option TailClass) :
    ((byTail dp b w).seriesAt s).Perm ((expand b required dp).seriesAt s) := by
  rw [expand_required h]
  cases s with
  | none => exact byTail_recurse_all h hw
  | some c => exact prop_10_11_all h hw c

theorem expand_one (h : OrbitInput dp (bdLabel b)) (hw : w ∈ selections dp (bdLabel b))
    (z : DualPart → ℕ) (s : Option TailClass) :
    evaluate ((expand b z dp).seriesAt s) 1 1 =
      evaluate ((byTail dp b w).seriesAt s) 1 1 := by
  rw [evaluate_one, evaluate_one, (expand_actual h hw s).length_eq, expand_shift,
    expand_shift b required, shift, shift, List.length_map, List.length_map]

theorem expand_degree (h : OrbitInput dp (bdLabel b)) (hw : w ∈ selections dp (bdLabel b))
    {z : DualPart → ℕ} {s : Option TailClass} {u : Exponent}
    (hu : u ∈ (expand b z dp).seriesAt s) :
    u.1 + u.2 + 2 * total required dp = orbitDim dp (bdLabel b) + 2 * total z dp := by
  rw [expand_shift, shift] at hu
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
  have he : (total required dp+v.1, total required dp+v.2) ∈ (byTail dp b w).seriesAt s := by
    rw [(expand_actual h hw s).mem_iff, expand_shift, shift]
    exact List.mem_map.mpr ⟨v,hv,rfl⟩
  have hd := byTail_degree h hw he
  dsimp only at hd ⊢
  omega

theorem expand_degreeSum (h : OrbitInput dp (bdLabel b)) (hw : w ∈ selections dp (bdLabel b))
    (z : DualPart → ℕ) (s : Option TailClass) :
    degreeSum (orbitDim dp (bdLabel b)) ((expand b z dp).seriesAt s) =
      if total z dp = total required dp then ((byTail dp b w).seriesAt s).length else 0 := by
  split
  · next he =>
    rw [expand_shift, he, ← expand_shift b required]
    rw [degreeSum_eq (fun u hu ↦ byTail_degree h hw ((expand_actual h hw s).mem_iff.mpr hu)),
      (expand_actual h hw s).length_eq]
  · next he =>
    apply Finset.sum_eq_zero
    intro i hi
    have hn := Finset.mem_range.mp hi
    apply List.count_eq_zero.mpr
    intro hu
    have hd := expand_degree h hw hu
    dsimp only at hd
    omega

theorem expand_iff (h : OrbitInput dp (bdLabel b)) (hw : w ∈ selections dp (bdLabel b))
    (z : DualPart → ℕ) (s : Option TailClass) :
    (∀ u, coeff ((expand b z dp).seriesAt s) u = (orderedPaintings dp b w s u).card) ↔
      total z dp = total required dp := by
  simp only [← byTail_card]
  constructor
  · intro he
    by_cases hn : dp = []
    · subst dp
      rfl
    by_contra ht
    have hs := expand_degreeSum h hw z s
    rw [ite_eq_right ht] at hs
    simp only [degreeSum, he] at hs
    exact (byTail_positive h hw hn s).ne' ((byTail_degreeSum h hw s).symm.trans hs)
  · intro ht u
    rw [expand_shift, ht, ← expand_shift]
    exact (expand_actual h hw s).symm.count_eq u

end DualPart.Iteration

namespace DualPart.Iteration
open SignatureCounts

variable {dp : DualPart} {b : Bool} {w : PPSet} {a x y : ℕ}

private theorem decision_card (v : PPSet) :
    v.card = v.descendCM.card + (if 0 ∈ v then 1 else 0) := by
  have he : v.descendCM.image (· + 1) = v.erase 0 := by
    ext i
    cases i <;> simp [PPSet.mem_descendCM]
  have hc := congrArg Finset.card he
  rw [Finset.card_image_of_injective _ Nat.succ_injective] at hc
  rw [hc]
  split
  · next hv => exact (Finset.card_erase_add_one hv).symm
  · next hv => simp [hv]

theorem primitive_card_step (h : OrbitInput (x :: y :: dp) (bdLabel b)) :
    (primitivePairs (x :: y :: dp) (bdLabel b)).card =
      (primitivePairs dp (bdLabel b)).card +
        (if 0 ∈ primitivePairs (x :: y :: dp) (bdLabel b) then 1 else 0) := by
  have h₁ := primitivePairs_descend (x :: y :: dp)
    (show (bdLabel b).IsLiftFrom (cmLabel b) by cases b <;> exact .inl rfl)
  have h₂ := primitivePairs_descend (y :: dp)
    (show (cmLabel b).IsLiftFrom (bdLabel b) by cases b <;> exact .inl rfl)
  rw [h.regular, List.tail_cons] at h₁
  rw [h.tail.regular, List.tail_cons] at h₂
  have he : (primitivePairs (x :: y :: dp) (bdLabel b)).descendCM =
      primitivePairs dp (bdLabel b) := by
    cases b <;> exact (congrArg PPSet.descendCM h₁).trans h₂
  rw [decision_card, he]

def printed (b : Bool) (l : DualPart) : ℕ := printedExponent l b

/-- Sum of row lengths with even one-based index. -/
def evenRowSum : DualPart → ℕ
  | [] | [_] => 0
  | _ :: y :: l => y + evenRowSum l

theorem total_required {dp : DualPart} (h : OrbitInput dp (bdLabel b)) :
    total required dp + dp.length / 2 = evenRowSum dp := by
  match dp with
  | [] | [_] => simp [total, evenRowSum]
  | x :: y :: l =>
    have hn := h.tail.head_pos
    have hi := total_required (bd_rest h)
    simp only [total, required, BMSZ.Orbit.second_cons, BMSZ.Orbit.first_cons,
      List.length_cons, evenRowSum]
    omega

theorem total_printed {dp : DualPart} (h : OrbitInput dp (bdLabel b)) :
    total (printed b) dp =
      dp.length / 2 * (dp.length - dp.length / 2) + (primitivePairs dp (bdLabel b)).card := by
  match dp with
  | [] =>
    simp [total, primitivePairs, h.regular]
  | [x] =>
    have he : primitivePairs [x] (bdLabel b) = ∅ := by
      ext i
      rw [mem_primitivePairs]
      cases b <;> simp [bdLabel, RootType.pairStart, row, h.regular, List.getD]
    simp [total, he]
  | x :: y :: l =>
    rw [total, printed, printedExponent, dualFirstColumn_eq h, total_printed (bd_rest h),
      primitive_card_step h]
    have ha : (l.length+1+1)/2 = l.length/2 + 1 := by omega
    have hb : l.length+1+1-(l.length/2+1) = (l.length-l.length/2)+1 := by omega
    simp only [List.length_cons, ha, hb, Nat.add_mul, Nat.mul_add, one_mul, mul_one]
    split <;> omega

/-- Closed criterion for a fully expanded formula with the shifts of the paper. -/
theorem total_printed_iff (h : OrbitInput dp (bdLabel b)) :
    total (printed b) dp = total required dp ↔
      evenRowSum dp = dp.length / 2 * (dp.length - dp.length / 2 + 1) +
        (primitivePairs dp (bdLabel b)).card := by
  rw [total_printed h, ← total_required h, Nat.mul_add, Nat.mul_one]
  omega

theorem expand_printed_iff (h : OrbitInput dp (bdLabel b)) (hw : w ∈ selections dp (bdLabel b))
    (s : Option TailClass) :
    (∀ u, coeff ((expand b (printed b) dp).seriesAt s) u =
      (orderedPaintings dp b w s u).card) ↔
      evenRowSum dp = dp.length / 2 * (dp.length - dp.length / 2 + 1) +
        (primitivePairs dp (bdLabel b)).card := by
  rw [expand_iff h hw, total_printed_iff h]

end DualPart.Iteration

namespace DualPart.Iteration
open SignatureCounts

variable {dp : DualPart} {b : Bool} {w : PPSet} {a : ℕ}

/-- The symplectic or metaplectic count with all the smaller orthogonal
polynomials computed recursively. -/
def readExpansion (a : ℕ) (dp : DualPart) (b : Bool) (z : DualPart → ℕ)
    (read : Terms → ℕ) : ℕ :=
  classSum (decide (0 ∈ primitivePairs (a :: dp) (cmLabel b)))
    (fun c ↦ read ((expand b z dp).seriesAt (some c)))

theorem readExpansion_one (h : OrbitInput (a :: dp) (cmLabel b))
    (hw : w ∈ selections (a :: dp) (cmLabel b)) (z : DualPart → ℕ) :
    readExpansion a dp b z (fun l ↦ evaluate l 1 1) =
      Fintype.card (Paintings (a :: dp) (cmLabel b) w) := by
  rw [prop_10_12_all h hw, readCM_classSum, readExpansion]
  simp only [expand_one (cm_orbit_tail h) (cm_selection h hw)]
  simp only [evaluate_one, Triple.seriesAt]

theorem readExpansion_degreeSum (h : OrbitInput (a :: dp) (cmLabel b))
    (hw : w ∈ selections (a :: dp) (cmLabel b)) (z : DualPart → ℕ) :
    readExpansion a dp b z (degreeSum (orbitDim dp (bdLabel b))) =
      if total z dp = total required dp then Fintype.card (Paintings (a :: dp) (cmLabel b) w)
      else 0 := by
  rw [prop_10_12_all h hw, readCM_classSum, readExpansion]
  simp only [expand_degreeSum (cm_orbit_tail h) (cm_selection h hw)]
  simp only [Triple.seriesAt]
  by_cases he : total z dp = total required dp <;> simp [he, classSum]

theorem readExpansion_iff (h : OrbitInput (a :: dp) (cmLabel b))
    (hw : w ∈ selections (a :: dp) (cmLabel b)) (z : DualPart → ℕ) :
    readExpansion a dp b z (degreeSum (orbitDim dp (bdLabel b))) =
      Fintype.card (Paintings (a :: dp) (cmLabel b) w) ↔ total z dp = total required dp := by
  rw [readExpansion_degreeSum h hw]
  split
  · next he => simp [he]
  · next he => simp [he, (prop_10_12_positive h hw).ne]

/-- Proposition 10.12 summed over real forms using only the printed recurrences. -/
theorem readExpansion_printed_iff (h : OrbitInput (a :: dp) (cmLabel b))
    (hw : w ∈ selections (a :: dp) (cmLabel b)) :
    readExpansion a dp b (printed b) (degreeSum (orbitDim dp (bdLabel b))) =
      Fintype.card (Paintings (a :: dp) (cmLabel b) w) ↔
      evenRowSum dp = dp.length / 2 * (dp.length - dp.length / 2 + 1) +
        (primitivePairs dp (bdLabel b)).card := by
  rw [readExpansion_iff h hw, total_printed_iff (cm_orbit_tail h)]

end DualPart.Iteration
