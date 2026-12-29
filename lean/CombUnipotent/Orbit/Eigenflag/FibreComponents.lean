import CombUnipotent.Orbit.Eigenflag.FibreResidues

/-! # Comparison of a fibre completion with its point completions -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open AdicCompletion

variable {A B : Type*} [CommRing A] [CommRing B]
  {f : A →+* B} {I : Ideal A} {n m : ℕ}

variable {ι : Type*} [Finite ι] {J : ι → Ideal A}

variable {u : AdicCompletion I A →+* ∀ i, AdicCompletion (J i) A}

/-- On every finite residue ring u sends a representative to
the same representative at each point. -/
def fibre_components (u : AdicCompletion I A →+* ∀ i, AdicCompletion (J i) A) : Prop :=
  ∀ (x : AdicCompletion I A) n b, Ideal.Quotient.mk (I^n) b = evalₐ I n x →
    ∀ i, Ideal.Quotient.mk (J i ^ n) b = evalₐ (J i) n (u x i)

omit [Finite ι] in
theorem fibre_components_exists (h : ∀ i, I ≤ J i) :
    ∃ u : AdicCompletion I A →+* ∀ i, AdicCompletion (J i) A, fibre_components u := by
  choose g hg using fun i ↦ completion_factor (h i)
  refine ⟨RingHom.pi g,fun x n b hb i ↦ ?_⟩
  change _ = evalₐ (J i) n (g i x)
  rw [hg,← hb]
  rfl

omit [Finite ι] in
theorem fibre_components.of (h : fibre_components u) (b : A) (i : ι) :
    u (AdicCompletion.of I A b) i = AdicCompletion.of (J i) A b := by
  apply ext_evalₐ
  intro n
  rw [evalₐ_of]
  exact (h _ _ b (evalₐ_of I n b).symm i).symm

omit [Finite ι] in
theorem fibre_components.injective {c : ℕ} (h : fibre_components u) (hc₀ : 1 ≤ c)
    (hu : ∀ n, (⨅ i, J i ^ (c*n)) ≤ I^n) : Function.Injective u := by
  intro x y hxy
  apply ext_evalₐ
  intro n
  obtain ⟨b,hb⟩ := Ideal.Quotient.mk_surjective (evalₐ I (c*n) x)
  obtain ⟨d,hd⟩ := Ideal.Quotient.mk_surjective (evalₐ I (c*n) y)
  have hn : n ≤ c*n := by simpa only [one_mul] using Nat.mul_le_mul_right n hc₀
  rw [← eval_representative hn hb,← eval_representative hn hd]
  apply Ideal.Quotient.eq.mpr
  apply fibre_residue hu
  intro i
  rw [h _ _ _ hb,h _ _ _ hd,hxy]

end BMSZ.Orbit.Eigenflag
