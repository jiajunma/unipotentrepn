import CombUnipotent.AC.ExactProjection
import CombUnipotent.AC.EquivSymbols
import CombUnipotent.AC.HCBoundedCycles
import CombUnipotent.Homogeneous.PositiveClasses

noncomputable section
namespace BMSZ.AC.HC.Projection
open Module Orbit Orbit.Levi Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open Homogeneous hiding Poly
open scoped Classical Fibres TensorProduct

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
  {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z] {M : HC s X} {N : HC s Y} {R : HC s Z}
  [FiniteDimensional ℂ V] {xs : DualPart}
open BMSZ.Theory.Annihilator Counting.Continuation
attribute [local instance 2000] LieRing.ofAssociativeRing

/-- An actual irreducible quotient reached by an injective projection makes the source simple. -/
theorem simple_of_image (p : Projection M N) (hp : Function.Injective p.p) (hn : N.Irreducible) : M.Irreducible := by
  refine ⟨?_, ?_⟩
  · obtain ⟨y₁, y₂, hy⟩ := @Nontrivial.exists_pair_ne Y hn.1
    obtain ⟨x₁, hx₁⟩ := p.onto y₁
    obtain ⟨x₂, hx₂⟩ := p.onto y₂
    refine ⟨⟨x₁, x₂, ?_⟩⟩
    intro h
    apply hy
    rw [← hx₁, ← hx₂, h]
  · intro U hu
    rcases hn.2 (U.map p.p) (p.respects.map hu) with hbot | htop
    · left
      refine le_antisymm ?_ bot_le
      intro x hx
      rw [Submodule.mem_bot]
      apply hp
      have hxmap : p.p x ∈ U.map p.p := ⟨x, hx, rfl⟩
      rw [hbot, Submodule.mem_bot] at hxmap
      simpa using hxmap
    · right
      refine le_antisymm le_top ?_
      intro x hx
      have hmem : p.p x ∈ U.map p.p := by simp [htop]
      rcases hmem with ⟨u, huU, hpu⟩
      have hux : u = x := hp hpu
      simpa [hux] using huU

end BMSZ.AC.HC.Projection
