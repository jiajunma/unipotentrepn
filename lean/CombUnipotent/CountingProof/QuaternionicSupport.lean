import CombUnipotent.CountingProof.SignatureSupportCount

/-!
# Exact support of the quaternionic signature polynomials

The two coordinates are complex dimensions. Every complete pair has
a lower bound in each coordinate and a freely divisible even remainder.
Equal paired rows kill the factor, including at the boundary of the band.
-/

namespace Quaternionic

open DualPart
open BMSZ.Orbit (Signs bothEven)

variable {n : ℕ} {a b : Fin n → ℕ} {dp : DualPart}

/-- The possible first coordinates of a sequence of admissible cuts. -/
theorem positive_range (hab : ∀ i, a i ≤ b i) (p : ℕ) :
    (∃ r : Splits a b, positive a b r = p) ↔
      p % 2 = 0 ∧ 2 * (∑ i, a i) ≤ p ∧ p ≤ 2 * (∑ i, b i) := by
  induction n generalizing p with
  | zero =>
    simp [positive]
    omega
  | succ n ih =>
    let e : Fin (b 0 + 1 - a 0) × Splits (drop a) (drop b) ≃ Splits a b :=
      Fin.consEquiv (fun i ↦ Fin (b i + 1 - a i))
    have he (i : Fin (b 0 + 1 - a 0)) (r : Splits (drop a) (drop b)) :
        positive a b (e (i,r)) = 2 * a 0 + 2 * i.val + positive (drop a) (drop b) r := by
      rw [positive, Fin.sum_univ_succ]
      apply congrArg₂ Nat.add
      · rfl
      · apply Finset.sum_congr rfl
        intro j _
        rfl
    have ht : ∀ i, drop a i ≤ drop b i := fun i ↦ hab i.succ
    have hs : (∑ i, drop a i) ≤ ∑ i, drop b i := Finset.sum_le_sum fun i _ ↦ ht i
    have h₀ := hab 0
    rw [Fin.sum_univ_succ a, Fin.sum_univ_succ b]
    change _ ↔ p % 2 = 0 ∧ 2 * (a 0 + ∑ i, drop a i) ≤ p ∧ p ≤ 2 * (b 0 + ∑ i, drop b i)
    constructor
    · rintro ⟨r,hr⟩
      obtain ⟨⟨j,t⟩,rfl⟩ := e.surjective r
      have hb := (ih ht _).mp ⟨t,rfl⟩
      rw [he] at hr
      omega
    · intro hp
      let j := min (b 0 - a 0) (p / 2 - a 0 - ∑ i, drop a i)
      have hj : j < b 0 + 1 - a 0 := by unfold j; omega
      obtain ⟨r,hr⟩ := (ih ht (p - 2 * a 0 - 2 * j)).mpr (by unfold j; omega)
      refine ⟨e (⟨j,hj⟩,r),?_⟩
      rw [he,hr]
      dsimp only [j]
      omega

/-- Contribution of the even-numbered rows to each signature coordinate. -/
def lowerC (dp : DualPart) : ℕ := Iteration.evenRowSum dp + dp.length / 2

/-- Product of half the differences, with a final unpaired row if present. -/
def rowProduct : DualPart → ℕ
  | [] => 1
  | [x] => x/2 + 1
  | x :: y :: dp => ((x-y)/2) * rowProduct dp

private theorem cons_data (p : Heights) (x y : ℕ) :
    sizeC (Heights.cons x y p).a (Heights.cons x y p).b = x+y + sizeC p.a p.b ∧
    (∑ i, (Heights.cons x y p).a i) = x + ∑ i, p.a i ∧
    (∏ i, ((Heights.cons x y p).b i + 1 - (Heights.cons x y p).a i)) =
      (y+1-x) * ∏ i, (p.b i + 1 - p.a i) := by
  let a := (Heights.cons x y p).a
  let b := (Heights.cons x y p).b
  exact ⟨Fin.sum_univ_succ (fun i : Fin (p.n+1) ↦ a i + b i),
    Fin.sum_univ_succ (a : Fin (p.n+1) → ℕ),
    Fin.prod_univ_succ (fun i : Fin (p.n+1) ↦ b i + 1 - a i)⟩

private theorem pair_data (h : OrbitInput dp .C) :
    2 * sizeC (heights dp).a (heights dp).b + 1 = dp.sum ∧
    2 * (∑ i, (heights dp).a i) = lowerC dp ∧
    (∏ i, ((heights dp).b i + 1 - (heights dp).a i)) = rowProduct dp := by
  induction dp using List.twoStepInduction with
  | nil => have := h.length_C rfl; contradiction
  | singleton x =>
    have hx : x % 2 = 1 := h.head_mod
    obtain ⟨ha,hl,hp⟩ := cons_data empty 0 (x/2)
    rw [heights, ha, hl, hp]
    have he : sizeC empty.a empty.b = 0 := by
      change (∑ i : Fin 0, (empty.a i + empty.b i)) = 0
      simp
    have hs : (∑ i, empty.a i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Fin.elim0 i
    have hf : (∏ i, (empty.b i + 1 - empty.a i)) = 1 := by
      change (∏ i : Fin 0, (empty.b i + 1 - empty.a i)) = 1
      simp
    simp [he, hs, hf, lowerC, Iteration.evenRowSum, rowProduct]
    omega
  | cons_cons x y dp ih =>
    have hx : x % 2 = 1 := h.head_mod
    have hy : y % 2 = 1 := h.tail.head_mod
    obtain ⟨hd,hl,hp⟩ := ih h.tail.tail
    have hf : x/2 + 1 - (y+1)/2 = (x-y)/2 := by omega
    obtain ⟨ha,hb,hc⟩ := cons_data (heights dp) ((y+1)/2) (x/2)
    unfold lowerC at hl
    rw [heights, ha, hb, hc, hf, hp, rowProduct]
    simp only [List.sum_cons, lowerC, Iteration.evenRowSum, List.length_cons]
    clear ha hb hc hp hf
    exact ⟨by omega, by omega, trivial⟩

/-- The complete diagonal, with step two, including both compact endpoints when allowed. -/
theorem countC_positive_iff (h : OrbitInput dp .C) (z : Signs) :
    0 < countC dp z ↔ DualPart.Quasi dp .C ∧ z.1 + z.2 = orbitDim dp .C ∧
      bothEven z ∧ lowerC dp ≤ min z.1 z.2 := by
  obtain ⟨hd,hl,_⟩ := pair_data h
  rw [sizeC, Finset.sum_add_distrib] at hd
  have hg (r : Splits (heights dp).a (heights dp).b) := sign_degree (heights dp) r
  have hs := (input_C h).ordered
  simp only [countC, Finset.card_pos, Finset.nonempty_def, Finset.mem_filter,
    Finset.mem_univ, true_and, ← quasi_C h, orbitDim, bothEven]
  constructor
  · rintro ⟨r,rfl⟩
    have hq := (splits_nonempty hs).mp ⟨r⟩
    have hr := (positive_range (hs.le hq) (splitSign (heights dp) r).1).mp ⟨r,rfl⟩
    have ht := hg r
    rw [sizeC, Finset.sum_add_distrib] at ht
    exact ⟨hq,by omega⟩
  · rintro ⟨hq,hz,he,hb⟩
    obtain ⟨r,hr⟩ := (positive_range (hs.le hq) z.1).mpr (by omega)
    change (splitSign (heights dp) r).1 = z.1 at hr
    have ht := hg r
    rw [sizeC, Finset.sum_add_distrib] at ht
    exact ⟨r,Prod.ext hr (by omega)⟩

/-- All unmarked and marked choices are included in the product. -/
theorem card_ExtC (h : OrbitInput dp .C) : Nat.card (ExtC dp) = rowProduct dp := by
  rw [Nat.card_congr (reduceC h), Nat.card_eq_fintype_card, card_CStar (input_C h).separated]
  exact (pair_data h).2.2

private theorem data_D (h : OrbitInput dp .D) :
    leading dp + sizeC (heights dp.tail).a (heights dp.tail).b = dp.sum/2 ∧
    (∏ i, ((heights dp.tail).b i + 1 - (heights dp.tail).a i)) = rowProduct dp.tail := by
  cases dp with
  | nil => simp [leading, sizeC, heights, empty, rowProduct]
  | cons x dp =>
    have hx : x % 2 = 1 := h.head_mod
    obtain ⟨hd,_,hp⟩ := pair_data (dp := dp) h.tail
    refine ⟨?_,hp⟩
    simp only [leading, List.headD_cons, List.tail_cons, List.sum_cons]
    omega

theorem card_ExtD (h : OrbitInput dp .D) : Nat.card (ExtD dp) = rowProduct dp.tail := by
  rw [Nat.card_congr (reduceD h), Nat.card_eq_fintype_card,
    card_DStar (input_D h).tail.separated (input_D h).left]
  exact (data_D h).2

theorem countD_product (h : OrbitInput dp .D) (z : Signs) :
    countD dp z = if z = (dp.sum/2,dp.sum/2) then rowProduct dp.tail else 0 := by
  obtain ⟨hd,hp⟩ := data_D h
  unfold sizeC at hd
  simp only [countD, hd, hp, eq_comm]

theorem countD_positive_iff (h : OrbitInput dp .D) (z : Signs) :
    0 < countD dp z ↔ DualPart.Quasi dp .D ∧ z = (dp.sum/2,dp.sum/2) := by
  have hp : 0 < rowProduct dp.tail ↔ DualPart.Quasi dp .D := by
    rw [← card_ExtD h, Nat.card_pos_iff, and_iff_left (inferInstance : Finite (ExtD dp))]
    exact (nonempty_D h).1
  rw [countD_product h]
  split <;> simp_all

private theorem fibre_iff {s : BMSZ.Analysis.Kind} {xs : DualPart} {A : Type} [Finite A]
    {f : A → BMSZ.Orbit.SYD} {p : A → Signs} (h : Corresponds s xs f p) (z : Signs) :
    (Fibre s xs z).Nonempty ↔ 0 < Nat.card {t // p t = z} := by
  rw [Nat.card_pos_iff, and_iff_left (inferInstance : Finite {t // p t = z})]
  exact Set.nonempty_coe_sort.symm.trans
    (Equiv.ofBijective _ (h.prop_4_11 z).bijective).symm.nonempty_congr

theorem fibre_C_nonempty (h : OrbitInput dp .C) (z : Signs) :
    (Fibre .Cstar (bvCols dp .C) z).Nonempty ↔ DualPart.Quasi dp .C ∧
      z.1 + z.2 = orbitDim dp .C ∧ bothEven z ∧ lowerC dp ≤ min z.1 z.2 := by
  rw [fibre_iff (fixed_C h), countC_eq h, countC_positive_iff h]

theorem fibre_D_nonempty (h : OrbitInput dp .D) (z : Signs) :
    (Fibre .Dstar (bvCols dp .D) z).Nonempty ↔
      DualPart.Quasi dp .D ∧ z = (dp.sum/2,dp.sum/2) := by
  rw [fibre_iff (fixed_D h), countD_eq h, countD_positive_iff h]

section Product

variable {R : Type*} [CommSemiring R]

/-- Formula of Proposition 10.13 iterated through all pairs.
A pair of equal rows contributes zero. -/
theorem series_product (hs : Separated a b) (x y : R) :
    series a b x y = ∏ i, if a i ≤ b i then
      (x*y)^(2*a i) * nu (b i - a i) x y else 0 := by
  induction n with
  | zero => simp [series_empty]
  | succ n ih =>
    rw [Fin.prod_univ_succ]
    split
    · next h =>
      rw [prop_10_13_step hs h, ih hs.rest]
      rfl
    · next h =>
      rw [zero_mul]
      apply Finset.sum_eq_zero
      intro t _
      exact (h ((t.lo 0).trans (t.hi 0))).elim

/-- The coefficient of a signature is the number of paintings at exactly that real form. -/
theorem countC_product (h : OrbitInput dp .C) (x y : R) :
    (∑ i : Fin dp.sum, countC dp (i.val,dp.sum-1-i.val) • (x ^ i.val * y ^ (dp.sum-1-i.val))) =
      ∏ i, if (heights dp).a i ≤ (heights dp).b i then
        (x*y)^(2*(heights dp).a i) * nu ((heights dp).b i - (heights dp).a i) x y else 0 := by
  have hd := (pair_data h).1
  have he := (input_C h).separated
  rw [← series_product he]
  let t := heights dp
  let e := cycleC he
  rw [series, ← e.symm.sum_comp]
  simp only [countC, Finset.card_filter, Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  have hr : splitSign t r = (e.symm r).sign := by
    simpa only [e, Equiv.apply_symm_apply] using splitSign_eq he (e.symm r)
  have hp := (e.symm r).total
  let j : Fin dp.sum := ⟨(e.symm r).p,by omega⟩
  rw [Finset.sum_eq_single j]
  · have hz : splitSign t r = (j.val,dp.sum-1-j.val) :=
      hr.trans (Prod.ext rfl (show (e.symm r).q = dp.sum-1-(e.symm r).p by omega))
    change splitSign (heights dp) r = _ at hz
    rw [ite_eq_left hz, one_smul]
    exact congrArg (fun k ↦ x ^ j.val * y ^ k)
      (show dp.sum-1-j.val = (e.symm r).q by change dp.sum-1-(e.symm r).p = _; omega)
  · intro k _ hkj
    have hn : splitSign (heights dp) r ≠ (k.val,dp.sum-1-k.val) := by
      intro ha
      exact hkj (Fin.ext (congrArg Prod.fst (ha.symm.trans hr)))
    rw [ite_eq_right hn, zero_smul]
  · simp

end Product
end Quaternionic
