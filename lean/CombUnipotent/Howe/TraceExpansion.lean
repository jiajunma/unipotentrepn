import CombUnipotent.Howe.TraceWords

/-!
# Finite ordered differential equations and their leading terms

A list records the first operator applied at its head. A presentation
keeps every coefficient and word, including words of smaller order.
The leading polynomial is evaluated by keeping the terms of maximal
allowed length. Neither a nonzero operator nor independence of words
is assumed.
-/

noncomputable section
namespace BMSZ.Howe.Scale
open Finset
open scoped Classical

variable {ι A : Type} [Ring A] [Algebra ℂ A] {D : ι → A}
  {T U : A} {p q : (ι → ℂ) → ℂ} {m n : ℕ}

def evalList {B : Type} [Monoid B] (f : ι → B) : List ι → B
  | [] => 1
  | i :: w => evalList f w * f i

theorem eval_append {B : Type} [Monoid B] (f : ι → B) (v w : List ι) :
    evalList f (v ++ w) = evalList f w * evalList f v := by
  induction v with
  | nil => simp [evalList]
  | cons i v ih => rw [List.cons_append,evalList,evalList,ih,mul_assoc]

theorem list_letters {B : Type} [Monoid B] (f : ι → B) (w : Fin m → ι) :
    evalList f (List.ofFn w).reverse = letters f m w := by
  induction m with
  | zero => simp [evalList,letters]
  | succ m ih =>
    rw [List.ofFn_succ,List.reverse_cons,eval_append,evalList,evalList,one_mul,letters]
    exact congrArg (f (w 0) * ·) (ih (Fin.tail w))

def Expansion (D : ι → A) (n : ℕ) (T : A) (p : (ι → ℂ) → ℂ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (w : I → List ι) (k : I → ℂ),
    (∀ i, (w i).length ≤ n) ∧ T = ∑ i, k i • evalList D (w i) ∧
      ∀ ξ, p ξ = ∑ i, if (w i).length = n then k i * evalList ξ (w i) else 0

theorem Expansion.zero (D : ι → A) (n : ℕ) : Expansion D n 0 0 := by
  refine ⟨Empty,inferInstance,Empty.elim,Empty.elim,fun i ↦ Empty.elim i,?_,?_⟩ <;> simp

theorem Expansion.one (D : ι → A) : Expansion D 0 1 1 := by
  refine ⟨Unit,inferInstance,fun _ ↦ [],fun _ ↦ 1,?_,?_,?_⟩ <;> simp [evalList]

theorem Expansion.weaken (h : Expansion D m T p) (h₀ : m < n) : Expansion D n T 0 := by
  obtain ⟨I,d,w,k,hw,hk,_⟩ := h
  refine ⟨I,d,w,k,fun i ↦ (hw i).trans h₀.le,hk,fun ξ ↦ ?_⟩
  exact (sum_eq_zero fun i _ ↦ ite_eq_right ((hw i).trans_lt h₀).ne).symm

theorem Expansion.smul (h : Expansion D n T p) (c : ℂ) :
    Expansion D n (c • T) (fun ξ ↦ c * p ξ) := by
  obtain ⟨I,d,w,k,hw,hk,hp⟩ := h
  refine ⟨I,d,w,fun i ↦ c * k i,hw,?_,fun ξ ↦ ?_⟩
  · rw [hk,smul_sum]
    simp only [smul_smul]
  simp only [hp,mul_sum,mul_ite,mul_zero,mul_assoc]

theorem Expansion.add (h : Expansion D n T p) (h' : Expansion D n U q) :
    Expansion D n (T+U) (p+q) := by
  obtain ⟨I,d,w,k,hw,hk,hp⟩ := h
  obtain ⟨J,e,v,l,hv,hl,hq⟩ := h'
  refine ⟨I ⊕ J,inferInstance,Sum.elim w v,Sum.elim k l,?_,?_,fun ξ ↦ ?_⟩
  · rintro (i|j)
    · exact hw i
    · exact hv j
  · rw [hk,hl,Fintype.sum_sum_type]
    rfl
  rw [Pi.add_apply,hp,hq,Fintype.sum_sum_type]
  rfl

theorem Expansion.sum {J : Type} (s : Finset J) (F : J → A) (G : J → (ι → ℂ) → ℂ)
    (h : ∀ j ∈ s, Expansion D n (F j) (G j)) :
    Expansion D n (∑ j ∈ s, F j) (∑ j ∈ s, G j) := by
  induction s using Finset.induction_on with
  | empty => simpa using Expansion.zero D n
  | @insert j s hj ih =>
    rw [sum_insert hj,sum_insert hj]
    exact (h j (mem_insert_self ..)).add (ih fun i hi ↦ h i (mem_insert_of_mem hi))

end BMSZ.Howe.Scale
