import CombUnipotent.Howe.JointMinorWeight

/-!
# The top weight of the flag polynomial

Each column of the diagram contributes its active row and column
traces once. The multiplicity of an index in all the active sets is
the corresponding part of the partition.
-/

noncomputable section
namespace BMSZ.Howe.JointTest
open Module MvPolynomial Finset
open scoped Classical ComplexConjugate

open BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.Fischer
open BMSZ.Theory.SiegelJacobi
variable {ι : Type} {l : ℕ} (z : Fin l → Fin l → ι) (u : Fin l → ℕ)

theorem sum_cut (f : Fin l → ℂ) :
    ∑ k ∈ range (∑ i, u i), ∑ i ∈ cut u k, f i = ∑ i, (u i : ℂ) * f i := by
  simp only [cut,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  have he : (range (∑ a, u a)).filter (· < u i) = range (u i) := by
    have hi : u i ≤ ∑ a, u a := single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
    ext j
    simp only [mem_filter,mem_range]
    exact and_iff_right_of_imp fun h ↦ lt_of_lt_of_le h hi
  rw [← sum_filter,he,sum_const,card_range,nsmul_eq_mul]

variable [Fintype ι]

theorem product_weight {α : Type} (w : ι → ι → ℂ) (s : Finset α)
    (f : α → Poly ι) (g : α → ℂ) (he : ∀ i, field w (f i) = g i • f i) :
    field w (∏ i ∈ s, f i) = (∑ i ∈ s, g i) • ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp [field]
  | insert a s ha ih =>
    rw [prod_insert ha,sum_insert ha,field_product,he,ih,smul_mul_assoc,
      mul_smul_comm,add_smul]

theorem flag_weight (hu : Antitone u)
    (r c : Fin l → Fin l → ℂ)
    (hr : ∀ i j, j < i → r i j = 0) (hc : ∀ i j, j < i → c i j = 0)
    (w : ι → ι → ℂ) (he : ∀ i j, field w (X (z i j)) =
      (∑ a, r a i • (X (z a j) : Poly ι)) + (∑ a, c a j • X (z i a))) :
    field w (flag z u) = (∑ i, (u i : ℂ) * (r i i + c i i)) • flag z u := by
  rw [← sum_cut,flag]
  exact product_weight w _ _ _ (fun k ↦ minor_weight z u hu k r c hr hc w he)

theorem flag_killed (hu : Antitone u)
    (r c : Fin l → Fin l → ℂ)
    (hr : ∀ i j, j ≤ i → r i j = 0) (hc : ∀ i j, j ≤ i → c i j = 0)
    (w : ι → ι → ℂ) (he : ∀ i j, field w (X (z i j)) =
      (∑ a, r a i • (X (z a j) : Poly ι)) + (∑ a, c a j • X (z i a))) :
    field w (flag z u) = 0 := by
  rw [flag_weight z u hu r c (fun _ _ h ↦ hr _ _ h.le) (fun _ _ h ↦ hc _ _ h.le) w he]
  simp [fun i ↦ hr i i le_rfl,fun i ↦ hc i i le_rfl]

end BMSZ.Howe.JointTest
