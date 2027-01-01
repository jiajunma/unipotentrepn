import CombUnipotent.AC.AugmentObjects
import CombUnipotent.AC.PacketClassExact
import CombUnipotent.AC.AugLineModel

noncomputable section

namespace BMSZ.AC.PacketDescent.Augmentation

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment Fock OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q} {χ : G → ℂ}

/-- No nonzero submodule of the complex line is proper. -/
theorem line_compact_simple (a : Label s χ) : CompactSimple (line a) := by
  constructor
  · change Nontrivial ℂ
    infer_instance
  · intro U _hU
    let V : Submodule ℂ ℂ := U
    change V = ⊥ ∨ V = ⊤
    by_cases h : V = ⊥
    · exact Or.inl h
    · right
      obtain ⟨x, hxV, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
      apply le_antisymm le_top
      intro y _hy
      have hmem : (y / x) • x ∈ V := V.smul_mem (y / x) hxV
      have heq : (y / x) • x = y := by
        rw [smul_eq_mul]
        exact div_mul_cancel₀ y hx0
      rwa [heq] at hmem

end BMSZ.AC.PacketDescent.Augmentation
