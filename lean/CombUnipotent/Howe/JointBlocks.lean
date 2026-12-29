import CombUnipotent.Howe.JointMinors

/-!
# Restriction of the two triangular fields to a square minor

Allow independent triangular changes of the row and column
labels. Since each set of active labels is an initial segment,
a change of an active label stays inside the same minor.
-/

noncomputable section
namespace BMSZ.Howe.JointTest
open Module MvPolynomial Finset
open scoped Classical ComplexConjugate

open BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.Fischer
open BMSZ.Theory.SiegelJacobi
variable {ι : Type} {l : ℕ} (z : Fin l → Fin l → ι) (u : Fin l → ℕ)
open scoped Matrix

def block (s : Finset (Fin l)) (r : Fin l → Fin l → ℂ) : Matrix s s (Poly ι) :=
  Matrix.of fun i j ↦ C (r i j)

theorem block_trace (s : Finset (Fin l)) (r : Fin l → Fin l → ℂ) :
    (block (ι := ι) s r).trace = C (∑ i ∈ s, r i i) := by
  rw [Matrix.trace,map_sum,sum_subtype (p := (· ∈ s)) s (fun _ ↦ Iff.rfl)]
  rfl

theorem triangular_sum (hu : Antitone u) (k : ℕ)
    (r : Fin l → Fin l → ℂ) (hr : ∀ i j, j < i → r i j = 0)
    (i : cut u k) (f : Fin l → Poly ι) :
    ∑ a, r a i • f a = ∑ a : cut u k, r a i • f a := by
  rw [← sum_subtype (p := (· ∈ cut u k)) (cut u k) (fun _ ↦ Iff.rfl) (fun a ↦ r a i • f a)]
  symm
  refine sum_subset (subset_univ _) fun a _ ha ↦ ?_
  have h : i.val < a := lt_of_not_ge fun hi ↦ ha ((mem_cut u a k).mpr
    (lt_of_lt_of_le ((mem_cut u i k).mp i.prop) (hu hi)))
  rw [hr _ _ h,zero_smul]

theorem block_change (hu : Antitone u) (k : ℕ)
    (r c : Fin l → Fin l → ℂ)
    (hr : ∀ i j, j < i → r i j = 0) (hc : ∀ i j, j < i → c i j = 0)
    (i j : cut u k) :
    (∑ a, r a i • (X (z a j) : Poly ι)) + (∑ a, c a j • X (z i a)) =
      ((block (ι := ι) (cut u k) r)ᵀ * arrayOn z (cut u k) +
        arrayOn z (cut u k) * block (ι := ι) (cut u k) c) i j := by
  rw [triangular_sum u hu k r hr,triangular_sum u hu k c hc,Matrix.add_apply,
    Matrix.mul_apply,Matrix.mul_apply]
  apply congrArg₂ (· + ·)
  · exact sum_congr rfl fun _ _ ↦ (MvPolynomial.C_mul').symm
  · refine sum_congr rfl fun a _ ↦ ?_
    rw [mul_comm]
    exact MvPolynomial.C_mul'.symm

end BMSZ.Howe.JointTest
