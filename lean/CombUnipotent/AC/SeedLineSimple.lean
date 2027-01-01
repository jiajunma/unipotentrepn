import CombUnipotent.AC.SeedLine
import CombUnipotent.AC.SeedAction

noncomputable section

namespace BMSZ.AC.PacketDescent.Seed

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
variable [Subsingleton V]

/-- Each specified compact line is simple as a pair. -/
theorem line_simple (a : Label s) : (line a).action.Irreducible := by
  refine ⟨?_, ?_⟩
  · change Nontrivial ℂ
    infer_instance
  · intro U _
    change Submodule ℂ ℂ at U
    by_cases h : U = ⊥
    · exact Or.inl h
    · right
      obtain ⟨x, hx, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
      apply le_antisymm le_top
      intro y _
      let z : ℂ := y
      have hm := U.smul_mem (z / x) hx
      change (z / x) * x ∈ U at hm
      rw [div_mul_cancel₀ z hne] at hm
      exact hm

end BMSZ.AC.PacketDescent.Seed
