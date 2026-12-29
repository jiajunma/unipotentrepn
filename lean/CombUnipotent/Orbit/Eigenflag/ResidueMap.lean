import CombUnipotent.Orbit.Eigenflag.CompletionFactor

/-! # Induced maps between completions and their residue classes -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open AdicCompletion

variable {A B : Type*} [CommRing A] [CommRing B]
  {f : A →+* B} {I : Ideal A} {n m : ℕ}

variable {J : Ideal B}

/-- The map on residues when f carries I into J. -/
def residue_map (h : I.map f ≤ J) (n : ℕ) : A ⧸ I^n →+* B ⧸ J^n :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp f) (by
    intro a ha
    change Ideal.Quotient.mk _ (f a) = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply Ideal.pow_right_mono h n
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem f ha)

theorem residue_map_mk (h : I.map f ≤ J) (n : ℕ) (a : A) :
    residue_map h n (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (f a) := rfl

/-- A homomorphism on completions realizing f on every finite
residue quotient. -/
def realizes_residues (I : Ideal A) (J : Ideal B) (f : A →+* B)
    (u : AdicCompletion I A →+* AdicCompletion J B) : Prop :=
  ∀ (x : AdicCompletion I A) n a, Ideal.Quotient.mk (I^n) a = evalₐ I n x →
    Ideal.Quotient.mk (J^n) (f a) = evalₐ J n (u x)

theorem realize_residues (h : I.map f ≤ J) :
    ∃ u, realizes_residues I J f u := by
  have hu : ∀ {m n} (hmn : m ≤ n) x,
      Ideal.Quotient.factorPow J hmn (residue_map h n x) =
        residue_map h m (Ideal.Quotient.factorPow I hmn x) := by
    intro m n hmn x
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  obtain ⟨u,he⟩ := compatible_lift (residue_map h) hu
  refine ⟨u,fun x n a ha ↦ ?_⟩
  rw [he,← ha,residue_map_mk]

theorem realizes_residues.of {u} (h : realizes_residues I J f u) (a : A) :
    u (AdicCompletion.of _ _ a) = AdicCompletion.of _ _ (f a) := by
  apply ext_evalₐ
  intro n
  rw [evalₐ_of]
  exact (h _ _ a (evalₐ_of I n a).symm).symm

end BMSZ.Orbit.Eigenflag
