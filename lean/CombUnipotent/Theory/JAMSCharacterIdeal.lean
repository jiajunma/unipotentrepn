import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.RingTheory.TwoSidedIdeal.Kernel
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Algebra.Basic

/-! # Two-sided kernels of characters and scalar actions -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.TrivialWeight
open TwoSidedIdeal

theorem proper_over_character {U : Type} [Ring U] [Algebra ℂ U] (ε : U →ₐ[ℂ] ℂ)
    (I : TwoSidedIdeal U) (hI : I ≠ ⊤) (h : TwoSidedIdeal.ker ε ≤ I) :
    I = TwoSidedIdeal.ker ε := by
  apply le_antisymm
  · intro u hu
    rw [TwoSidedIdeal.mem_ker]
    have hker : u - algebraMap ℂ U (ε u) ∈ TwoSidedIdeal.ker ε := by
      rw [TwoSidedIdeal.mem_ker]
      simp [ε.commutes]
    have hu' : u - algebraMap ℂ U (ε u) ∈ I := h hker
    have hscalar : algebraMap ℂ U (ε u) ∈ I := by
      have hs := I.sub_mem hu hu'
      rwa [sub_sub_cancel] at hs
    by_cases he : ε u = 0
    · exact he
    · exfalso
      have h1 : (1 : U) ∈ I := by
        have hm := I.mul_mem_left (algebraMap ℂ U ((ε u)⁻¹))
          (algebraMap ℂ U (ε u)) hscalar
        rwa [← map_mul, inv_mul_cancel₀ he, map_one] at hm
      exact hI (I.one_mem_iff.mp h1)
  · exact h

theorem character_proper {U : Type} [Ring U] [Algebra ℂ U] (ε : U →ₐ[ℂ] ℂ) :
    TwoSidedIdeal.ker ε ≠ ⊤ := by
  intro h
  have h1 : (1 : U) ∈ TwoSidedIdeal.ker ε :=
    (TwoSidedIdeal.ker ε).one_mem_iff.mpr h
  have h0 : ε (1 : U) = 0 := (TwoSidedIdeal.mem_ker ε).mp h1
  rw [map_one] at h0
  exact one_ne_zero h0

theorem scalar_kernel {U : Type} [Ring U] [Algebra ℂ U] (ε : U →ₐ[ℂ] ℂ) {V : Type}
    [AddCommGroup V] [Module ℂ V] [Nontrivial V] :
    TwoSidedIdeal.ker ((Algebra.ofId ℂ (Module.End ℂ V)).comp ε) = TwoSidedIdeal.ker ε := by
  apply TwoSidedIdeal.ext
  intro u
  rw [TwoSidedIdeal.mem_ker, TwoSidedIdeal.mem_ker, AlgHom.comp_apply]
  constructor
  · intro h
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have h' : ε u • v = 0 :=
      congrArg (fun f : Module.End ℂ V => f v) h
    exact (smul_eq_zero.mp h').resolve_right hv
  · intro h
    rw [h, map_zero]

end BMSZ.Theory.Paper.JAMS.TrivialWeight
