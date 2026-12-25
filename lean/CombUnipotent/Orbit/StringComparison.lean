import CombUnipotent.Orbit.StandardString

/-!
# The primitive indices agree with the multiplicity spaces of (9.6)

A dimension argument avoids any choice of a splitting of the primitive
quotient. Each string contributes its signature as a lower bound.
There is no room for a strict inequality at any length.
-/

noncomputable section

namespace BMSZ.Orbit
open Module LinearMap ClassicalSpace SYD

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {X : Module.End ℂ V} {l : ℕ}

namespace RealElement

variable (h : RealElement C X)

def mass (h : RealElement C X) (n : ℕ) :=
  (n+1) * ((h.pair n).1 + (h.pair n).2)

/-- The unused dimension records all longer chains, also when the
given cutoff is too small to kill X. -/
theorem mass_sum (l : ℕ) :
    (∑ i : Fin l, h.mass i) + l * column X l + powerRank X l = finrank ℂ V := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    rw [← ih,rank_step X l,← h.pair_size l]
    unfold mass
    ring

end RealElement

variable {M : Fin l → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]
  [∀ i, FiniteDimensional ℂ (M i)]

omit [FiniteDimensional ℂ V] in
/-- The dimension content of (9.6) follows from its vector space isomorphism. -/
theorem decomposition_size (e : ((i : Fin l) → Fin (i.val+1) → M i) ≃ₗ[ℂ] V) :
    (∑ i : Fin l, (i.val+1) * finrank ℂ (M i)) = finrank ℂ V := by
  rw [← e.finrank_eq,finrank_pi_fintype]
  apply Finset.sum_congr rfl
  intro i _
  rw [finrank_pi_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]

namespace StandardString

variable {D : ∀ i, ClassicalSpace (M i)} (A : ∀ i, StandardString C X (D i) i.val)
  (h : RealElement C X)
include A

omit A in
theorem compare_of_le (hb : ∀ i, (D i).gradingSignature ≤ h.pair i.val)
    (hd : (∑ i : Fin l, (i.val+1) * finrank ℂ (M i)) = finrank ℂ V) :
    X^l = 0 ∧ ∀ i : Fin l, h.pair i.val = (D i).gradingSignature := by
  have hle (i : Fin l) (_ : i ∈ Finset.univ) : (i.val+1) * finrank ℂ (M i) ≤ h.mass i := by
    obtain ⟨hp,hq⟩ := hb i
    rw [← (D i).gradingSignature_sum]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add hp hq)
  have hi := Finset.sum_le_sum hle
  have hs := h.mass_sum l
  have he : (∑ i : Fin l, (i.val+1) * finrank ℂ (M i)) = ∑ i : Fin l, h.mass i := by omega
  refine ⟨range_eq_bot.mp (Submodule.finrank_eq_zero.mp (show powerRank X l = 0 by omega)),?_⟩
  intro i
  have hc := (Finset.sum_eq_sum_iff_of_le hle).mp he i (Finset.mem_univ i)
  have hv := Nat.mul_left_cancel (Nat.succ_pos _) hc
  have ht := (D i).gradingSignature_sum
  obtain ⟨hp,hq⟩ := hb i
  exact Prod.ext (by omega) (by omega)

theorem compare (hd : (∑ i : Fin l, (i.val+1) * finrank ℂ (M i)) = finrank ℂ V) :
    X^l = 0 ∧ ∀ i : Fin l, h.pair i.val = (D i).gradingSignature :=
  compare_of_le h (fun i ↦ (A i).dominates h) hd

omit A in
theorem read_eq_of_le (hb : ∀ i, (D i).gradingSignature ≤ h.pair i.val)
    (e : ((i : Fin l) → Fin (i.val+1) → M i) ≃ₗ[ℂ] V) :
    h.read l = List.ofFn fun i ↦ (D i).gradingSignature := by
  obtain ⟨hz,he⟩ := compare_of_le h hb (decomposition_size e)
  have len (n k : ℕ) : (h.readFrom n k).length = k := by
    induction k generalizing n with
    | zero => rfl
    | succ k ih => simp only [RealElement.readFrom,List.length_cons,ih]
  apply List.ext_getElem (by rw [RealElement.read,len,List.length_ofFn])
  intro i hi hi'
  have he' := he ⟨i,by simpa using hi'⟩
  have hv := h.read_value hz i
  rw [value,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi] at hv
  rw [List.getElem_ofFn]
  exact hv.trans he'

/-- Agreement of (9.8) and the intrinsic algorithm, as a literal list. -/
theorem read_eq (e : ((i : Fin l) → Fin (i.val+1) → M i) ≃ₗ[ℂ] V) :
    h.read l = List.ofFn fun i ↦ (D i).gradingSignature :=
  read_eq_of_le h (fun i ↦ (A i).dominates h) e

end StandardString
end BMSZ.Orbit
