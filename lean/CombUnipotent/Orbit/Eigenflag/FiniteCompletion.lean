import CombUnipotent.Orbit.Eigenflag.UniformPower

/-! # Finite inclusions retain their cokernel bound on completion -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open AdicCompletion

variable {A B : Type*} [CommRing A] [CommRing B]
  {f : A →+* B} {I : Ideal A} {n m : ℕ}

variable {J : Ideal B}

/-- If a power clears the cokernel before completion, the
same power clears it after completion. Lift approximations
with the uniform loss given by the contraction estimate. -/
theorem realizes_residues.power {c : ℕ} {s : A} {u}
    (h : realizes_residues I (I.map f) f u) (hc : contracts_powers I f c)
    (hs : power_bound f s n) : power_bound u (AdicCompletion.of I A s) n := by
  intro y
  let J := I.map f
  choose b hb using fun m ↦ Ideal.Quotient.mk_surjective (evalₐ J (m+c) y)
  choose a ha using fun m ↦ hs (b m)
  have h₀ : ∀ i j, i ≤ j → a i - a j ∈ I ^ i := by
    intro i j hij
    apply hc
    rw [map_sub,ha,ha,← mul_sub]
    apply Ideal.mul_mem_left
    apply Ideal.Quotient.eq.mp
    exact (hb i).trans (eval_representative (Nat.add_le_add_right hij c) (hb j)).symm
  obtain ⟨x,hx⟩ := completion_representative h₀
  refine ⟨x,ext_evalₐ (fun m ↦ ?_)⟩
  have hm := eval_representative (Nat.le_add_right m c) (hb m)
  rw [← h _ _ _ (hx m).symm,map_mul,map_pow,h.of,evalₐ_of,
    ha,map_mul,map_pow,hm]

theorem finite_completion [IsNoetherianRing A] (I : Ideal A)
    (hf : f.Finite) (hi : Function.Injective f) :
    ∃ u : AdicCompletion I A →+* AdicCompletion (I.map f) B,
      realizes_residues I (I.map f) f u ∧ Function.Injective u ∧
      ∀ s n, power_bound f s n → power_bound u (AdicCompletion.of I A s) n := by
  obtain ⟨c,hc⟩ := finite_contraction I hf hi
  obtain ⟨u,hu⟩ := realize_residues (le_refl (I.map f))
  exact ⟨u,hu,hu.injective hc,fun _ _ h ↦ hu.power hc h⟩

end BMSZ.Orbit.Eigenflag
