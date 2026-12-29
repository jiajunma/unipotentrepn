import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.Order.Atoms
import Mathlib.Data.Complex.Basic

/-! # Proper ideals and full central characters -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.AdjointSpace
open TwoSidedIdeal

theorem character_zero_on_ideal {U : Type} [Ring U] [Algebra ℂ U]
    (χ : Subalgebra.center ℂ U →ₐ[ℂ] ℂ) (I : TwoSidedIdeal U) (hi : I ≠ ⊤)
    (ho : ∀ z : Subalgebra.center ℂ U, χ z = 0 → z.val ∈ I) (z : Subalgebra.center ℂ U)
    (hz : z.val ∈ I) :
    χ z = 0 := by
  have hmem : z.val - algebraMap ℂ U (χ z) ∈ I := by
    apply ho (z - algebraMap ℂ (Subalgebra.center ℂ U) (χ z))
    rw [map_sub, χ.commutes]
    simp
  have hs : algebraMap ℂ U (χ z) ∈ I := by
    have t := I.sub_mem hz hmem
    rwa [sub_sub_cancel] at t
  by_contra h
  have ht := I.mul_mem_left (algebraMap ℂ U ((χ z)⁻¹)) (algebraMap ℂ U (χ z)) hs
  rw [← map_mul, inv_mul_cancel₀ h, map_one] at ht
  exact hi (I.one_mem_iff.mp ht)

theorem unique_maximal_of_greatest {U : Type} [Ring U] [Algebra ℂ U]
    (χ : Subalgebra.center ℂ U →ₐ[ℂ] ℂ) (M : TwoSidedIdeal U) (hm : M ≠ ⊤)
    (ho : ∀ z : Subalgebra.center ℂ U, χ z = 0 → z.val ∈ M)
    (hg : ∀ I : TwoSidedIdeal U, I ≠ ⊤ → (∀ z : Subalgebra.center ℂ U, χ z = 0 → z.val ∈ I) → I ≤ M) :
    ∃! I : TwoSidedIdeal U, IsCoatom I ∧ ∀ z : Subalgebra.center ℂ U, χ z = 0 → z.val ∈ I := by
  refine ⟨M, ⟨⟨hm, ?_⟩, ho⟩, ?_⟩
  · intro J hj
    by_contra hJ
    exact hj.not_ge (hg J hJ (fun z hz => hj.le (ho z hz)))
  · intro I hI
    have hle : I ≤ M := hg I hI.1.1 hI.2
    by_contra hne
    exact hm (hI.1.2 M (lt_of_le_of_ne hle hne))

end BMSZ.Theory.Paper.JAMS.AdjointSpace
