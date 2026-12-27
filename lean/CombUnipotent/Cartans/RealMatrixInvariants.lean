import CombUnipotent.Cartans.RealMatrixIntertwiners

/-! # The real and compact line counts are invariant under Cartan conjugacy -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Change
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open FormData
variable {I K : Type} [DecidableEq I] [DecidableEq K]
  (D : FormData I) (E : FormData K) {e : I ≃ K} {c : I → ℂ} {f : Vec I ≃ₗ[ℂ] Vec K}

theorem J_letter (i : I) : D.J (letter i) = D.j i • letter (D.real i) := by
  have he (k : I) : D.real k = i ↔ k = D.real i := by
    rw [← D.real.injective.eq_iff (a := k) (b := D.real i),D.real_sq]
  funext k
  by_cases h : k = D.real i <;> simp [J_apply,letter_apply,he,h,D.j_real,D.real_sq]

theorem map_real (he : lineMap f e c) (hf : ∀ x, f (D.J x) = E.J (f x)) (i : I) :
    e (D.real i) = E.real (e i) := by
  by_contra hn
  have hi := hf (letter i)
  rw [J_letter,map_smul,(he _).2,(he i).2,map_smulₛₗ,J_letter] at hi
  have hc := congrFun hi (e (D.real i))
  simp only [Pi.smul_apply,smul_eq_mul,letter_apply,ite_true,ite_eq_right hn,
    mul_one,mul_zero] at hc
  exact mul_ne_zero (left_ne_zero_of_mul_eq_one (D.j_sq _)) (he _).1 hc

variable [Fintype I] [Fintype K]

theorem map_partner (he : lineMap f e c) (hf : ∀ x y, E.B (f x) (f y) = D.B x y) (i : I) :
    e (D.partner i) = E.partner (e i) := by
  by_contra hn
  have hi := hf (letter i) (letter (D.partner i))
  rw [(he _).2,(he _).2,LinearMap.BilinForm.smul_left,
    LinearMap.BilinForm.smul_right,B_letter,B_letter] at hi
  simp only [letter_apply,ite_true,ite_eq_right (Ne.symm hn),mul_zero,mul_one] at hi
  exact left_ne_zero_of_mul_eq_one (D.b_sq _) hi.symm

def count (p : Perm I) := ∑ i, if p i = i then (1 : ℕ) else 0

theorem count_eq {u : Perm I} {v : Perm K} (h : ∀ i, e (u i) = v (e i)) :
    count u = count v := by
  rw [count,count,← Equiv.sum_comp e (fun j ↦ if v j = j then (1 : ℕ) else 0)]
  simp only [← h,e.injective.eq_iff]

def conjugate (S : Set (I → ℂ)) (T : Set (K → ℂ)) : Prop :=
  ∃ g : Vec I ≃ₗ[ℂ] Vec K, (∀ x y, E.B (g x) (g y) = D.B x y) ∧
    (∀ x, g (D.J x) = E.J (g x)) ∧ across g S T

theorem invariants {S : Set (I → ℂ)} {T : Set (K → ℂ)}
    (hs : separates S) (ht : separates T) (hc : conjugate D E S T) :
    Fintype.card I = Fintype.card K ∧ count D.real = count E.real ∧
      count D.grade = count E.grade := by
  obtain ⟨g,hb,hj,ha⟩ := hc
  obtain ⟨q,b,hq⟩ := match_lines g hs ht ha
  have hr := map_real D E hq hj
  have hp := map_partner D E hq hb
  refine ⟨Fintype.card_congr q,count_eq hr,count_eq (e := q) ?_⟩
  intro i
  rw [grade_apply,grade_apply,hp,hr]

end BMSZ.Counting.RealMatrix.Change
