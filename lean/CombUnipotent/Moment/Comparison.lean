import CombUnipotent.Moment.Highest

/-! # Identification of all graded multiplicity pairs by the dimension of (9.6) -/

noncomputable section

namespace BMSZ.Moment
open Module LinearMap Module.End Orbit
open scoped Classical

namespace Strings
open ClassicalSpace SYD Complex StringSpace
open scoped ComplexConjugate

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (C : ClassicalSpace V) (D : ClassicalSpace W)

open Signed

variable {C : ClassicalSpace V} [FiniteDimensional ℂ V]
  {T : Module.End ℂ V} {l : ℕ} {M : Fin l → Type*}
  [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)] [∀ i, FiniteDimensional ℂ (M i)]
  {A : ∀ i, ClassicalSpace (M i)}

theorem dimension (ht : T ∈ C.p) (l : ℕ) :
    (∑ i : Fin l, (i.val+1) * ((pair C T i).1 + (pair C T i).2)) +
      l * column T l + powerRank T l = finrank ℂ V := by
  choose H h using heads C ht
  have he := Jordan.dimension_partial (H := H) (fun i ↦ (h i).basis) l
  rw [← he,Finset.sum_range]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  rw [← (h i.val).dimensions]
  exact congrArg (_ * ·) (h i.val).space.dim_total

theorem compare_of_le (ht : T ∈ C.p)
    (hb : ∀ i, (A i).gradingSignature ≤ pair C T i.val)
    (hd : (∑ i : Fin l, (i.val+1) * finrank ℂ (M i)) = finrank ℂ V) :
    T^l = 0 ∧ ∀ i : Fin l, pair C T i.val = (A i).gradingSignature := by
  have hle (i : Fin l) (_ : i ∈ Finset.univ) :
      (i.val+1) * finrank ℂ (M i) ≤ (i.val+1) * ((pair C T i).1 + (pair C T i).2) := by
    obtain ⟨hp,hq⟩ := hb i
    rw [← (A i).gradingSignature_sum]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add hp hq)
  have hi := Finset.sum_le_sum hle
  have hs := dimension ht l
  have he : (∑ i : Fin l, (i.val+1) * finrank ℂ (M i)) =
      ∑ i : Fin l, (i.val+1) * ((pair C T i).1 + (pair C T i).2) := by omega
  refine ⟨range_eq_bot.mp (Submodule.finrank_eq_zero.mp (show powerRank T l = 0 by omega)),?_⟩
  intro i
  have hc := (Finset.sum_eq_sum_iff_of_le hle).mp he i (Finset.mem_univ i)
  have hv := Nat.mul_left_cancel (Nat.succ_pos _) hc
  have hz := (A i).gradingSignature_sum
  obtain ⟨hp,hq⟩ := hb i
  exact Prod.ext (by omega) (by omega)

theorem compare (ht : T ∈ C.p) (f : ∀ i, M i →ₗ[ℂ] V)
    (hb : ∀ i, Peak C (A i) T i.val (f i))
    (e : ((i : Fin l) → Fin (i.val+1) → M i) ≃ₗ[ℂ] V) :
    T^l = 0 ∧ Reads C T (List.ofFn fun i ↦ (A i).gradingSignature) := by
  obtain ⟨h,hp⟩ := compare_of_le (A := A) ht (fun i ↦ (hb i).dominates) (decomposition_size e)
  refine ⟨h,⟨l,h⟩,fun n ↦ ?_⟩
  rcases lt_or_ge n l with hn | hn
  · simpa [value,List.getD,hn] using hp ⟨n,hn⟩
  · rw [pair_vanish C h hn,value,List.getD_eq_getElem?_getD,List.getElem?_eq_none
        (by simpa using hn)]
    rfl

end Strings

end BMSZ.Moment
