import CombUnipotent.LeviExtension.EffectiveUniversal
import CombUnipotent.LeviExtension.EffectiveProduct
import CombUnipotent.AC.NilpotentIdeal

/-! # The nilpotent cone and the uniform matrix exponent on the source -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

open BMSZ.AC Analysis.SectionTen.Moment
variable {V S : Type} [AddCommGroup V] [Module ℂ V] [CommRing S] [Algebra ℂ S]
  [FiniteDimensional ℂ V] {Q : ClassicalSpace V}

theorem entries_nil (Q : ClassicalSpace V) (l : Coordinate V) :
    read l (universal V ^ (finrank ℂ V + 1)) ∈ nilIdeal Q := by
  intro x _ hx
  obtain ⟨n,hn⟩ := hx
  have h : x ^ finrank ℂ V = 0 :=
    LinearMap.ker_eq_top.mp (top_unique ((LinearMap.ker_eq_top.mpr hn).symm.le.trans
      (End.ker_pow_le_ker_pow_finrank _ _)))
  rw [universal_power,pow_succ,h,zero_mul,map_zero]

theorem matrixAt_power (φ : Poly V →ₐ[ℂ] S) (d : ℕ)
    (h : ∀ p ∈ nilIdeal Q ^ d, φ p = 0) :
    matrixAt φ ^ ((finrank ℂ V + 1) * d) = 0 := by
  apply read_ext
  intro l
  rw [matrixAt,← map_pow,read_specialize,map_zero,pow_mul]
  exact h _ (power_entries _ _ (entries_nil Q) _ _)

variable {N : Type} [AddCommGroup N] [Module ℂ N] [Module (Poly V) N]
  [IsScalarTower ℂ (Poly V) N]

theorem uniform_power (hs : Mixed.OnSlice Q N)
    (hn : ∀ y ∈ Symbols.support Q N, IsNilpotent y) :
    ∃ n : ℕ, 0 < n ∧ ∀ φ : Poly V →ₐ[ℂ] S,
      (∀ p ∈ Module.annihilator (Poly V) N, φ p = 0) → matrixAt φ ^ n = 0 := by
  obtain ⟨d,hd⟩ := Symbols.power_of_nil hs hn
  refine ⟨(finrank ℂ V + 1) * d + 1,Nat.succ_pos _,fun φ h ↦ ?_⟩
  have he := matrixAt_power (Q := Q) φ d fun p hp ↦
    h _ (Cycle.power_iff.mp hd hp)
  rw [pow_succ,he,zero_mul]

end BMSZ.Theory.LeviExtension.Effective
