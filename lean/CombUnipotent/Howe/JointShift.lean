import CombUnipotent.Howe.CenterTests

/-!
# Shifted partitions in the matrix coordinates

The test parameter is padded after the common initial square.
For either rank its diagonal weight splits into the contribution of
the partition and a term independent of it.
-/

noncomputable section
namespace BMSZ.Howe.JointTest
open Module MvPolynomial Finset
open scoped Classical ComplexConjugate

open BMSZ.Theory.GoodOscillator BMSZ.Howe.CenterTransfer
variable {k : ℕ}

def parts (u : List ℕ) (i : Fin u.length) := u.get i

theorem antitone_parts {u : List ℕ} (h : u.Pairwise (· ≥ ·)) : Antitone (parts u) := by
  intro i j e
  rcases e.eq_or_lt with rfl|e
  · exact le_rfl
  exact List.pairwise_iff_get.mp h i j e

def shift (m k : ℕ) (u : List ℕ) : List ℂ :=
  sample ((m:ℂ)/2 - 1) (u ++ List.replicate (k - u.length) 0)

theorem shift_length (m : ℕ) (u : List ℕ) (hu : u.length ≤ k) :
    (shift m k u).length = k := by
  rw [shift,sample_length,List.length_append,List.length_replicate]
  omega

theorem sample_entry (x : ℂ) (u : List ℕ) (i : ℕ) (hi : i < u.length) :
    (sample x u).getD i 0 = x - i + (u.getD i 0 : ℂ) := by
  induction u generalizing x i with
  | nil => simp at hi
  | cons a u ih =>
    cases i with
    | zero => simp [sample]
    | succ i =>
      rw [sample,List.getD_cons_succ,List.getD_cons_succ,ih _ _ (by simpa using hi)]
      push_cast
      ring

theorem shift_entry (m : ℕ) (u : List ℕ) (hu : u.length ≤ k) (i : Fin k) :
    (shift m k u).getD i.val 0 = (m:ℂ)/2 - 1 - i.val + (u.getD i.val 0 : ℂ) := by
  rw [shift,sample_entry _ _ _ (by rw [List.length_append,List.length_replicate];omega)]
  by_cases hi : i.val < u.length
  · simp [List.getD_eq_getElem?_getD,List.getElem?_append,hi]
  simp [List.getD_eq_getElem?_getD,List.getElem?_append,hi,
    show i.val-u.length < k-u.length by omega]

theorem pad_sum (u : List ℕ) (hu : u.length ≤ k) (d : Fin k → ℂ) :
    (∑ i : Fin k, (u.getD i.val 0 : ℂ) * d i) =
      ∑ j, (parts u j : ℂ) * d (Fin.castLE hu j) := by
  symm
  let f (i : Fin k) := (u.getD i.val 0 : ℂ) * d i
  calc
    _ = ∑ i ∈ univ.image (Fin.castLE hu), f i := by
      rw [sum_image (Fin.castLE_injective hu).injOn]
      refine sum_congr rfl fun j _ ↦ ?_
      simp [f,parts]
    _ = _ := by
      apply sum_subset (subset_univ _)
      intro i _ hi
      have h : u.length ≤ i.val := by
        by_contra! e
        exact hi (mem_image.mpr ⟨⟨i.val,e⟩,mem_univ _,Fin.ext rfl⟩)
      simp [f,List.getD_eq_getElem?_getD,List.getElem?_eq_none h]

variable {B : Type} [Ring B] [Algebra ℂ B] {g : Submodule ℂ B}

theorem shifted_weight (T : Triangle g k) (t : T.torus) (m : ℕ)
    (u : List ℕ) (hu : u.length ≤ k) :
    T.weight (shift m k u) t =
      (∑ i, (parts u i : ℂ) * T.coordinates t (Fin.castLE hu i)) +
      ∑ i, ((m:ℂ)/2 - 1 - i.val) * T.coordinates t i := by
  simp only [Triangle.weight,shift_entry m u hu,add_mul,sum_add_distrib]
  rw [pad_sum u hu,add_comm]

end BMSZ.Howe.JointTest
