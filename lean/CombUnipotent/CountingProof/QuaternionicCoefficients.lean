import CombUnipotent.CountingProof.QuaternionicSupport
import CombUnipotent.CountingProof.QuaternionicDescent

/-!
# Ordered coefficients in Counting Propositions 10.13 and 10.14

Read the cuts on the original shapes. An equal leading pair gives an
empty summation index. The descent of the empty D* shape is the C*
partition prescribed in §10.3.
-/

namespace Quaternionic

open DualPart
open BMSZ.Orbit (Signs bothEven)

variable {dp : DualPart} {x y : ℕ}

private def cuts (h : OrbitInput dp .C) : ExtC dp ≃ Splits (heights dp).a (heights dp).b :=
  (reduceC h).trans (cycleC (input_C h).separated)

private theorem cuts_sign (h : OrbitInput dp .C) (t : ExtC dp) :
    splitSign (heights dp) (cuts h t) = t.2.sign :=
  (splitSign_eq (input_C h).separated _).trans (reduceC_sign h t)

private def peel (a b : ℕ) (p : Heights) :
    Splits (Heights.cons a b p).a (Heights.cons a b p).b ≃
    Fin (b+1-a) × Splits p.a p.b :=
  (Fin.consEquiv (fun i : Fin (p.n+1) ↦
    Fin ((Heights.cons a b p).b i + 1 - (Heights.cons a b p).a i))).symm

private theorem peel_sign (a b : ℕ) (p : Heights)
    (r : Splits (Heights.cons a b p).a (Heights.cons a b p).b) :
    let u := peel a b p r
    let z := splitSign p u.2
    splitSign (Heights.cons a b p) r =
      (2*a+2*u.1.val+z.1,2*a+2*(b-u.1.val-a)+z.2) := by
  let t := Heights.cons a b p
  exact Prod.ext
    (Fin.sum_univ_succ (fun i : Fin (p.n+1) ↦ 2*t.a i + 2*(r i).val))
    (Fin.sum_univ_succ (fun i : Fin (p.n+1) ↦ 2*t.a i + 2*(t.b i - (r i).val - t.a i)))

private instance : Unique (Splits empty.a empty.b) where
  default := fun i ↦ Fin.elim0 i
  uniq _ := funext fun i ↦ Fin.elim0 i

/-- A one-row tail is indexed by the number of r symbols. -/
def singleCut (h : OrbitInput [x] .C) : ExtC [x] ≃ Fin (x/2+1) :=
  ((cuts h).trans (peel 0 (x/2) empty)).trans (Equiv.prodUnique _ _)

theorem singleCut_sign (h : OrbitInput [x] .C) (t : ExtC [x]) :
    t.2.sign = (2*(singleCut h t).val,2*(x/2-(singleCut h t).val)) := by
  have he := peel_sign 0 (x/2) empty (cuts h t)
  have hz (r : Splits empty.a empty.b) : splitSign empty r = (0,0) := by
    have he : sizeC empty.a empty.b = 0 := by
      change (∑ i : Fin 0, (empty.a i + empty.b i)) = 0
      simp
    have hs := sign_degree empty r
    rw [he] at hs
    exact Prod.ext (show _ = 0 by omega) (show _ = 0 by omega)
  dsimp only at he
  rw [← cuts_sign h t]
  have hf : ((peel 0 (x/2) empty) (cuts h t)).1.val = (singleCut h t).val := rfl
  exact he.trans (by rw [hz, hf]; simp)

/-- The first cut is independent of all the lower rows. When the first
pair is equal, the target is empty even if the lower rows have paintings. -/
def pairCuts (h : OrbitInput (x :: y :: dp) .C) :
    ExtC (x :: y :: dp) ≃ Fin ((x-y)/2) × ExtC dp :=
  ((cuts h).trans (peel ((y+1)/2) (x/2) (heights dp))).trans
    (Equiv.prodCongr (finCongr (by
      have hx : x%2 = 1 := h.head_mod
      have hy : y%2 = 1 := h.tail.head_mod
      omega)) (cuts h.tail.tail).symm)

theorem pairCuts_sign (h : OrbitInput (x :: y :: dp) .C) (t : ExtC (x :: y :: dp)) :
    let u := pairCuts h t
    t.2.sign = (y+1+2*u.1.val+u.2.2.sign.1,x-1-2*u.1.val+u.2.2.sign.2) := by
  let r := peel ((y+1)/2) (x/2) (heights dp) (cuts h t)
  have hx : x%2 = 1 := h.head_mod
  have hy : y%2 = 1 := h.tail.head_mod
  have hr : r.1.val < x/2+1-(y+1)/2 := r.1.isLt
  have ht : cuts h.tail.tail (pairCuts h t).2 = r.2 :=
    (cuts h.tail.tail).apply_symm_apply r.2
  have hf : (pairCuts h t).1.val = r.1.val := rfl
  dsimp only
  rw [← cuts_sign h t, ← cuts_sign h.tail.tail (pairCuts h t).2, ht, hf]
  refine (peel_sign ((y+1)/2) (x/2) (heights dp) (cuts h t)).trans ?_
  dsimp only [r] at hr ⊢
  apply Prod.ext <;> dsimp only <;> omega

private theorem count_sum (h : OrbitInput dp .C) (z : Signs) :
    countC dp z = ∑ t : ExtC dp, if t.2.sign = z then 1 else 0 := by
  rw [← countC_eq h, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]

/-- The one-row clause of Proposition 10.13, including its zero-dimensional orbit. -/
theorem prop_10_13_single_coeff (h : OrbitInput [x] .C) (z : Signs) :
    countC [x] z = if bothEven z ∧ z.1+z.2 = x-1 then 1 else 0 := by
  have hx : x%2 = 1 := h.head_mod
  rw [count_sum h, ← (singleCut h).symm.sum_comp]
  simp only [singleCut_sign h, Equiv.apply_symm_apply, Prod.ext_iff]
  by_cases hz : bothEven z ∧ z.1+z.2 = x-1
  · rw [ite_eq_left hz]
    unfold bothEven at hz
    let i : Fin (x/2+1) := ⟨z.1/2,by omega⟩
    rw [Finset.sum_eq_single i]
    · change (if 2*(z.1/2) = z.1 ∧ 2*(x/2-z.1/2) = z.2 then 1 else 0) = 1
      rw [ite_eq_left (by omega)]
    · intro j _ hj
      exact ite_eq_right (fun he ↦ hj (Fin.ext (show j.val = z.1/2 by omega)))
    · simp
  · rw [ite_eq_right hz]
    unfold bothEven at hz
    apply Finset.sum_eq_zero
    intro j _
    exact ite_eq_right (by omega)

/-- Each cut contributes one coefficient of the twice-descended partition.
The two guards preclude underflow on either coordinate. -/
theorem prop_10_13_coeff (h : OrbitInput (x :: y :: dp) .C) (z : Signs) :
    countC (x :: y :: dp) z =
      ∑ i : Fin ((x-y)/2), if y+1+2*i.val ≤ z.1 ∧ x-1-2*i.val ≤ z.2 then
        countC dp (z.1-(y+1+2*i.val),z.2-(x-1-2*i.val)) else 0 := by
  rw [count_sum h, ← (pairCuts h).symm.sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  have hs (t : ExtC dp) : ((pairCuts h).symm (i,t)).2.sign =
      (y+1+2*i.val+t.2.sign.1,x-1-2*i.val+t.2.sign.2) :=
    (pairCuts_sign h _).trans (congrArg (fun u : Fin ((x-y)/2) × ExtC dp ↦
      (y+1+2*u.1.val+u.2.2.sign.1,x-1-2*u.1.val+u.2.2.sign.2))
        ((pairCuts h).apply_symm_apply (i,t)))
  simp only [hs]
  split
  · next hi =>
    rw [count_sum h.tail.tail]
    apply Finset.sum_congr rfl
    intro t _
    simp only [Prod.ext_iff]
    split_ifs <;> omega
  · next hi =>
    apply Finset.sum_eq_zero
    intro t _
    simp only [Prod.ext_iff]
    exact ite_eq_right (by omega)

theorem sum_countC (h : OrbitInput dp .C) :
    (∑ j : Fin dp.sum, countC dp (j.val,dp.sum-1-j.val)) = rowProduct dp := by
  have he := countC_product h (1 : ℕ) 1
  have hs := (input_C h).separated
  rw [← series_product hs, series] at he
  rw [← card_ExtC h, Nat.card_congr (reduceC h), Nat.card_eq_fintype_card]
  simpa using he

/-- Proposition 10.14 with the exact dual descent of §10.3, including
empty D*. The sum is over ordered signatures of the descended C* shape. -/
theorem prop_10_14_coeff (h : OrbitInput dp .D) (z : Signs) :
    let l := orbitDescent dp .D
    countD dp z = if z = (dp.sum/2,dp.sum/2) then
      ∑ j : Fin l.sum, countC l (j.val,l.sum-1-j.val) else 0 := by
  dsimp only
  rw [sum_countC (dp := orbitDescent dp .D) h.descent, countD_product h]
  cases dp <;> rfl

section OriginalTail

private theorem single_input (k : ℕ) : OrbitInput [2*k+1] .C := by
  refine ⟨by simp [List.sortedGE_iff_pairwise],by simp,?_,fun _ ↦ rfl,by simp⟩
  simp [GoodParity, oddRows]

/-- The descent of the empty D* object is the unique painting of the dual row [1]. -/
noncomputable def prop_10_8_Dstar (h : OrbitInput dp .D) :
    ExtD dp ≃ ExtC (orbitDescent dp .D) := by
  cases dp with
  | nil =>
    apply Fintype.equivOfCardEq
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, card_ExtD h,
      card_ExtC (dp := orbitDescent [] .D) h.descent]
    rfl
  | cons x dp => exact descendExtD h

/-- The original single-row painting is its whole tail. The twice-descended
dual orbit is [1], even when the input has no painted cells. -/
def prop_10_9_Cstar_single (x : ℕ) :
    ExtC [x] ≃ ExtC (orbitDescent (orbitDescent [x] .C) .D) × ExtC [x] :=
  let e : ExtC [1] ≃ Fin 1 := singleCut (single_input 0)
  letI : Unique (ExtC [1]) := e.unique
  (Equiv.uniqueProd (ExtC [x]) (ExtC [1])).symm

theorem prop_10_9_single_sign (t : ExtC [x]) :
    let u := prop_10_9_Cstar_single x t
    u.2 = t ∧ u.1.2.sign = (0,0) := by
  refine ⟨rfl,?_⟩
  let v := (prop_10_9_Cstar_single x t).1
  let h : OrbitInput [1] .C := single_input 0
  have hi : (singleCut h v).val < 1 := (singleCut h v).isLt
  exact (singleCut_sign h v).trans (by rw [show (singleCut h v).val = 0 by omega])

/-- Descent of the only right column leaves empty D*. -/
def descendExtC_single (h : OrbitInput [x] .C) (t : ExtC [x]) : ExtD [] :=
  (reduceD h.tail).symm (descentC (n := 0) (a := (heights [x]).a)
    (b := (heights [x]).b) (input_C h).separated (reduceC h t))

theorem prop_10_9_single_descent (h : OrbitInput [x] .C) (t : ExtC [x]) :
    let u := prop_10_9_Cstar_single x t
    let d := BMSZ.Orbit.second (bvCols [x] .C)
    u.1 = prop_10_8_Dstar h.tail (descendExtC_single h t) ∧
      t.2.sign = (d,d) + u.1.2.sign + u.2.2.sign := by
  let e : ExtC [1] ≃ Fin 1 := singleCut (single_input 0)
  have hd : BMSZ.Orbit.second (bvCols [x] .C) = 0 := (input_C h).cols.2.1
  dsimp only
  refine ⟨e.injective (Subsingleton.elim _ _),?_⟩
  rw [hd,(prop_10_9_single_sign t).2,(prop_10_9_single_sign t).1]
  simp

variable (h : OrbitInput (x :: y :: dp) .C) (hlt : y < x)

/-- C* descent on the original dual partitions before taking the second step. -/
def descendExtC (t : ExtC (x :: y :: dp)) : ExtD (y :: dp) :=
  (reduceD h.tail).symm (descentC (n := (heights dp).n)
    (a := (heights (x :: y :: dp)).a) (b := (heights (x :: y :: dp)).b)
    (input_C h).separated (reduceC h t))

theorem pairCuts_descent (t : ExtC (x :: y :: dp)) :
    (pairCuts h t).2 = descendExtD h.tail (descendExtC h t) := by
  apply (cuts h.tail.tail).injective
  have hf : cuts h.tail.tail (pairCuts h t).2 =
      (peel ((y+1)/2) (x/2) (heights dp) (cuts h t)).2 :=
    (cuts h.tail.tail).apply_symm_apply _
  rw [hf]
  have he : reduceC h.tail.tail (descendExtD h.tail (descendExtC h t)) =
      descentD (input_D h.tail).tail.separated (input_D h.tail).left
        (reduceD h.tail (descendExtC h t)) := (reduceC h.tail.tail).apply_symm_apply _
  let d := descentD (input_D h.tail).tail.separated (input_D h.tail).left
  let v : DStar (leading (y :: dp)) (heights dp).a (heights dp).b :=
    descentC (n := (heights dp).n) (a := (heights (x :: y :: dp)).a)
      (b := (heights (x :: y :: dp)).b) (input_C h).separated (reduceC h t)
  have hv : reduceD h.tail (descendExtC h t) = v := (reduceD h.tail).apply_symm_apply _
  exact (congrArg (cycleC (input_C h.tail.tail).separated) (he.trans (congrArg d hv))).symm

/-- The polynomial index of (10.13) is the number of cells of the
single-column tail in (10.7). -/
def widthC (x y : ℕ) := (x-y)/2-1

include h hlt in
private theorem width_eq : (x-y)/2 = widthC x y + 1 := by
  have hx : x%2 = 1 := h.head_mod
  have hy : y%2 = 1 := h.tail.head_mod
  unfold widthC
  omega

private def tailEquiv : Fin ((x-y)/2) ≃ ExtC [2*widthC x y+1] :=
  (finCongr (by rw [width_eq h hlt]; omega)).trans (singleCut (single_input _)).symm

/-- The two factors in (10.8) are actual painted bipartitions of the
twice-descended input and of the tail partition. -/
def prop_10_9_Cstar :
    ExtC (x :: y :: dp) ≃ ExtC dp × ExtC [2*widthC x y+1] :=
  (pairCuts h).trans ((Equiv.prodComm _ _).trans
    (Equiv.prodCongr (Equiv.refl _) (tailEquiv h hlt)))

private theorem read_tail (t : ExtC (x :: y :: dp)) :
    (singleCut (single_input _) (prop_10_9_Cstar h hlt t).2).val = (pairCuts h t).1.val := by
  simp only [prop_10_9_Cstar, tailEquiv, Equiv.trans_apply, Equiv.prodCongr_apply,
    Equiv.prodComm_apply, Prod.map, Prod.snd_swap, Equiv.apply_symm_apply]
  rfl

/-- The column is literally the prescribed part of Q, in its original order. -/
theorem prop_10_9_Cstar_cells (t : ExtC (x :: y :: dp)) (j : ℕ) (hj : j < widthC x y) :
    let a := (y+1)/2
    let τ := reduceC h t
    let σ := reduceC (single_input _) (prop_10_9_Cstar h hlt t).2
    a+j < x/2 ∧ τ.rightSymbol ⟨0,Nat.succ_pos _⟩ (a+j) =
      σ.rightSymbol ⟨0,Nat.succ_pos _⟩ j := by
  intro a τ σ
  let u := τ.t ⟨0,Nat.succ_pos _⟩
  let v := σ.t ⟨0,Nat.succ_pos _⟩
  have hu : u ≤ x/2 := τ.hi _
  have hv : v ≤ (2*widthC x y+1)/2 := σ.hi _
  have he : (2*widthC x y+1)/2 - v = x/2 - u := read_tail h hlt t
  have hx : x%2 = 1 := h.head_mod
  have hy : y%2 = 1 := h.tail.head_mod
  have hw := width_eq h hlt
  change a+j < x/2 ∧
    (if a+j < a then DRCSymbol.dot else if a+j < u then .s else .r) =
    (if j < 0 then .dot else if j < v then .s else .r)
  unfold a
  split_ifs <;> first | contradiction | exact ⟨by omega,rfl⟩ | omega

/-- Signature identity using the second BV column, as printed in Proposition 10.9. -/
theorem prop_10_9_Cstar_sign (t : ExtC (x :: y :: dp)) :
    let u := prop_10_9_Cstar h hlt t
    let d := BMSZ.Orbit.second (bvCols (x :: y :: dp) .C)
    u.1 = descendExtD h.tail (descendExtC h t) ∧
      t.2.sign = (d,d) + u.1.2.sign + u.2.2.sign := by
  refine ⟨pairCuts_descent h t,?_⟩
  have hx : x%2 = 1 := h.head_mod
  have hy : y%2 = 1 := h.tail.head_mod
  have hw := width_eq h hlt
  have hd : BMSZ.Orbit.second (bvCols (x :: y :: dp) .C) =
      if (y+1)/2 ≤ x/2 then 2*((y+1)/2) else 2*(x/2)+1 := (input_C h).cols.2.1
  rw [ite_eq_left (by omega)] at hd
  have hi := (pairCuts h t).1.isLt
  change t.2.sign = (_,_) + (pairCuts h t).2.2.sign + (prop_10_9_Cstar h hlt t).2.2.sign
  rw [hd, pairCuts_sign h, singleCut_sign (single_input _), read_tail h hlt]
  apply Prod.ext <;> dsimp only [Prod.fst_add, Prod.snd_add] <;> omega

end OriginalTail
end Quaternionic
