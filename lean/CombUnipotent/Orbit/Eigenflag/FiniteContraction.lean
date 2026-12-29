import CombUnipotent.Orbit.Eigenflag.ResidueMap
import Mathlib.RingTheory.AdicCompletion.Exactness

/-! # Artin–Rees and injectivity after completion of a finite inclusion -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

open AdicCompletion

variable {A B : Type*} [CommRing A] [CommRing B]
  {f : A →+* B} {I : Ideal A} {n m : ℕ}

variable {J : Ideal B}

/-- Uniform loss of precision for contraction from the
extended ideal. -/
def contracts_powers (I : Ideal A) (f : A →+* B) (c : ℕ) : Prop :=
  ∀ n a, f a ∈ I.map f ^ (n+c) → a ∈ I^n

/-- Artin–Rees applied to the image of the original ring. -/
theorem finite_contraction [IsNoetherianRing A] (I : Ideal A)
    (hf : f.Finite) (hi : Function.Injective f) : ∃ c, contracts_powers I f c := by
  let _ := f.toAlgebra
  have : Module.Finite A B := hf
  let l := Algebra.linearMap A B
  have hl : Function.Injective l := hi
  obtain ⟨c,hc⟩ := Ideal.exists_pow_inf_eq_pow_smul I (LinearMap.range l)
  refine ⟨c,fun n a ha ↦ ?_⟩
  have hb : l a ∈ (I^(n+c) • (⊤ : Submodule A B)) ⊓ LinearMap.range l := by
    refine ⟨?_,⟨a,rfl⟩⟩
    rw [Ideal.smul_top_eq_map,Ideal.map_pow]
    exact ha
  rw [hc (n+c) (Nat.le_add_left _ _),Nat.add_sub_cancel] at hb
  have hd : l a ∈ I^n • LinearMap.range l :=
    (smul_mono_right _ inf_le_right : I^n • (I^c • ⊤ ⊓ LinearMap.range l) ≤
      I^n • LinearMap.range l) hb
  rw [← Submodule.map_top,← Submodule.map_smul''] at hd
  obtain ⟨b,hb',he⟩ := hd
  rw [smul_eq_mul,Ideal.mul_top] at hb'
  exact hl he ▸ hb'

theorem realizes_residues.injective {c : ℕ} {u} (h : realizes_residues I (I.map f) f u)
    (hc : contracts_powers I f c) : Function.Injective u := by
  intro x y he
  apply ext_evalₐ
  intro n
  obtain ⟨b,hb⟩ := Ideal.Quotient.mk_surjective (evalₐ I (n+c) x)
  obtain ⟨d,hd⟩ := Ideal.Quotient.mk_surjective (evalₐ I (n+c) y)
  rw [← eval_representative (Nat.le_add_right n c) hb,
    ← eval_representative (Nat.le_add_right n c) hd]
  apply Ideal.Quotient.eq.mpr
  apply hc
  rw [map_sub,← Ideal.Quotient.eq,h _ _ _ hb,h _ _ _ hd,he]

end BMSZ.Orbit.Eigenflag
