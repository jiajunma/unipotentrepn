import CombUnipotent.Orbit.Eigenflag.CompletionMaps
import Mathlib.RingTheory.Finiteness.Ideal

/-! # Comparison of powers over a finite fibre -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open AdicCompletion

variable {A B : Type*} [CommRing A] [CommRing B]
  {f : A →+* B} {I : Ideal A} {n m : ℕ}

variable {ι : Type*} [Finite ι] {J : ι → Ideal A}

omit [Finite ι] in
theorem powers_comaximal
    (hc : Pairwise (fun i j ↦ IsCoprime (J i) (J j))) (n : ℕ) :
    Pairwise (fun i j ↦ IsCoprime (J i ^ n) (J j ^ n)) :=
  fun _ _ hij ↦ (hc hij).pow

omit [Finite ι] in
theorem comaximal_product [Fintype ι]
    (hc : Pairwise (fun i j ↦ IsCoprime (J i) (J j))) :
    ∏ i, J i = ⨅ i, J i := by
  have h := Ideal.prod_eq_iInf_of_pairwise_isCoprime
    (J := J) (s := Finset.univ) (fun _ _ _ _ hij ↦ hc hij)
  simpa only [Finset.mem_univ, iInf_true] using h

theorem comaximal_powers
    (hc : Pairwise (fun i j ↦ IsCoprime (J i) (J j))) (n : ℕ) :
    (⨅ i, J i) ^ n = ⨅ i, J i ^ n := by
  let _ := Fintype.ofFinite ι
  rw [← comaximal_product hc,← comaximal_product (powers_comaximal hc n),Finset.prod_pow]

/-- The enlarged exponents compare the point filtrations with
the fibre filtration without a reduced fibre hypothesis. -/
theorem cofinal_powers [IsNoetherianRing A]
    (hc : Pairwise (fun i j ↦ IsCoprime (J i) (J j))) (hr : I.radical = ⨅ i, J i) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ n, (⨅ i, J i ^ (c*n)) ≤ I^n := by
  obtain ⟨b,hb⟩ := Ideal.exists_radical_pow_le_of_fg I (IsNoetherian.noetherian _)
  refine ⟨b+1,Nat.succ_pos _,fun n ↦ ?_⟩
  rw [← comaximal_powers hc,← hr,pow_mul]
  exact Ideal.pow_right_mono ((Ideal.pow_le_pow_right (Nat.le_succ b)).trans hb) n

/-- Simultaneous representatives at each order. -/
theorem chinese_representative
    (hc : Pairwise (fun i j ↦ IsCoprime (J i) (J j))) (n : ℕ)
    (x : ∀ i, A ⧸ (J i)^n) :
    ∃ b : A, ∀ i, Ideal.Quotient.mk (J i ^ n) b = x i := by
  have hp := powers_comaximal hc n
  obtain ⟨u,hu⟩ := (Ideal.quotientInfRingEquivPiQuotient _ hp).surjective x
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective u
  exact ⟨b,fun i ↦ (Ideal.quotientInfRingEquivPiQuotient_mk_apply hp b i).symm.trans
    (congrFun hu i)⟩

end BMSZ.Orbit.Eigenflag
