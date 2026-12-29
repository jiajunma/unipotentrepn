import CombUnipotent.Howe.TaylorWord

/-!
# Scalar polynomials on a product chart

Use lists of coordinate indices for monomials. The number of factors
is the total degree. Repetitions of an index are allowed.
-/

noncomputable section
namespace BMSZ.Howe.Scale.Taylor
open Finset

variable {n m k : ℕ}

def monomial (w : List (Fin n)) (x : Box n) : ℂ :=
  (w.map fun i ↦ (x i : ℂ)).prod

theorem mono_zero (w : List (Fin n)) : monomial w 0 = if w = [] then 1 else 0 := by
  cases w <;> simp [monomial]

theorem mono_smul (w : List (Fin n)) (t : ℝ) (x : Box n) :
    monomial w (t • x) = (t : ℂ)^w.length * monomial w x := by
  induction w with
  | nil => simp [monomial]
  | cons i w ih =>
    change ((t • x) i : ℂ) * monomial w (t • x) =
      (t : ℂ)^(w.length+1) * ((x i : ℂ)*monomial w x)
    rw [ih, Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,pow_succ]
    ring

inductive Deg (m : ℕ) : (Box n → ℂ) → Prop
  | zero : Deg m (fun _ ↦ 0)
  | mono (w : List (Fin n)) (hw : w.length < m) : Deg m (monomial w)
  | add {f g} (hf : Deg m f) (hg : Deg m g) : Deg m (fun x ↦ f x + g x)
  | scale (a : ℂ) {f} (hf : Deg m f) : Deg m (fun x ↦ a * f x)

theorem Deg.sum {ι : Type} {s : Finset ι} (f : ι → Box n → ℂ) (h : ∀ i ∈ s, Deg m (f i)) :
    Deg m (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Deg.zero (n := n) (m := m))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj ↦ h j (mem_insert_of_mem hj))

theorem Deg.extend {f : Box n → ℂ} (h : Deg (m-k) f) (i : Fin n) :
    Deg m (fun x ↦ (x i : ℂ)^k * f x) := by
  induction h with
  | zero => simpa using (Deg.zero (n := n) (m := m))
  | mono w hw =>
    have a : (List.replicate k i ++ w).length < m := by
      simp only [List.length_append, List.length_replicate]
      omega
    convert Deg.mono _ a using 1
    funext x
    simp [monomial]
  | add _ _ a b =>
    simp only [mul_add]
    exact a.add b
  | scale z _ a =>
    convert a.scale z using 1
    funext x
    ring

theorem Deg.weighted {f : Box n → ℂ} (h : Deg (m-k) f) (i : Fin n) (t : ℝ) :
    Deg m (fun x ↦ weight k (t * x i) * f x) := by
  convert (h.extend i).scale (weight k t) using 1
  funext x
  rw [weight,weight,Complex.ofReal_mul,mul_pow]
  ring

variable {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]

omit [IsTopologicalAddGroup E] in
theorem evaluation {l : ℕ} (D : Fin l → E →L[ℂ] E) (m : ℕ) (t : ℝ)
    (j : Fin l → Fin n) (L : E →L[ℂ] ℂ) (v : E) :
    Deg m (fun x : Box n ↦ L (polynomial D m (fun i ↦ t * x (j i)) v)) := by
  induction l generalizing m L with
  | zero =>
    by_cases h : m = 0
    · simpa [polynomial,h] using (Deg.zero (n := n) (m := 0))
    have b := (Deg.mono (n := n) [] (show ([] : List (Fin n)).length < m from Nat.pos_of_ne_zero h)).scale (L v)
    simpa [polynomial,h,monomial] using b
  | succ l ih =>
    simp only [polynomial,map_sum,map_smul,smul_eq_mul]
    apply Deg.sum
    intro i _
    exact (ih (fun j ↦ D j.succ) (m-i) (fun a ↦ j a.succ)
      (L.comp ((D 0)^i))).weighted (j 0) t

theorem at_origin (D : Fin n → E →L[ℂ] E) (m : ℕ) (v : E) :
    polynomial D (m+1) 0 v = v := by
  induction n with
  | zero => simp [polynomial]
  | succ n ih =>
    rw [polynomial, sum_range_succ']
    have h (i : ℕ) : weight (i+1) 0 = 0 := by simp [weight]
    simp only [Pi.zero_apply,h,zero_smul,sum_const_zero,zero_add,weight_zero,
      one_smul,pow_zero,one_apply_eq_self,Nat.sub_zero]
    exact ih _

end BMSZ.Howe.Scale.Taylor
