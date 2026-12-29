import CombUnipotent.Orbit.Eigenflag.CompletionFactor

/-! # Simultaneous approximations at every point over a finite fibre -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open AdicCompletion

variable {A B : Type*} [CommRing A] [CommRing B]
  {f : A →+* B} {I : Ideal A} {n m : ℕ}

variable {ι : Type*} [Finite ι] {J : ι → Ideal A}

variable {c : ℕ}

omit [Finite ι] in
/-- A simultaneous representative at the enlarged order is
unique modulo the desired fibre power. -/
theorem fibre_residue (hu : ∀ n, (⨅ i, J i ^ (c*n)) ≤ I^n)
    {b d : A} (h : ∀ i, Ideal.Quotient.mk (J i ^ (c*n)) b =
      Ideal.Quotient.mk (J i ^ (c*n)) d) : b - d ∈ I^n := by
  apply hu n
  exact Ideal.mem_iInf.mpr fun i ↦ Ideal.Quotient.eq.mp (h i)

/-- Assemble independent approximations in each point completion
into representatives consistent for the fibre filtration. -/
theorem simultaneous_representatives
    (hc : Pairwise (fun i j ↦ IsCoprime (J i) (J j))) (hc₀ : 1 ≤ c)
    (hu : ∀ n, (⨅ i, J i ^ (c*n)) ≤ I^n)
    (x : ∀ i, AdicCompletion (J i) A) :
    ∃ b : ℕ → A, (∀ m n, m ≤ n → b m - b n ∈ I^m) ∧
      ∀ n i, Ideal.Quotient.mk ((J i)^n) (b n) = evalₐ (J i) n (x i) := by
  choose b hb using fun n ↦ chinese_representative hc (c*n)
    (fun i ↦ evalₐ (J i) (c*n) (x i))
  refine ⟨b,fun m n hmn ↦ ?_,fun n i ↦ ?_⟩
  · apply fibre_residue hu
    intro i
    exact (hb m i).trans (eval_representative (Nat.mul_le_mul_left c hmn) (hb n i)).symm
  · have hn : n ≤ c*n := by simpa only [one_mul] using Nat.mul_le_mul_right n hc₀
    exact eval_representative hn (hb n i)

end BMSZ.Orbit.Eigenflag
