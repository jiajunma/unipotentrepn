import CombUnipotent.Theory.GoodIntegralScalarDual

/-! # Realization-independent first-derivative tests for (7.21) -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open MeasureTheory Filter Topology
open scoped Classical ComplexConjugate

namespace Directional

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms
open Analysis.RootDensity

attribute [local instance] ClassicalGroup.dk_compact

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ}
  {L L' : Sections R}

structure ScalarTests (u : F.Coordinates k) (ψ : u.frame.native.large →* ℂ) : Prop where
  direct : ∃ L : Sections R, Nonempty (ScalarSection u ψ L) ∧ InfinitesimalAction L.τ
  dual : s = .Cstar ∨ s = .Dstar →
    ∃ M : Sections R, Nonempty (ScalarSection u (reciprocal ψ) M) ∧ InfinitesimalAction M.τ

theorem scalar_tests (S : ScalarSection u ψ L) (h : InfinitesimalAction L.τ)
    (h₁ : s ≠ .Cstar) (h₂ : s ≠ .Dstar) :
    ScalarTests u ψ :=
  ⟨⟨L,⟨S⟩,h⟩,fun e ↦ False.elim (e.elim h₁ h₂)⟩

theorem ScalarTests.regular (h : ScalarTests u ψ) (hψ : u.frame.native.Natural ψ)
    (T : ScalarSection u ψ L) (T' : ScalarSection u (reciprocal ψ) L') :
    WeakOn L.τ {d | Direction d} ∧ WeakOn L'.τ {d | Direction d} := by
  obtain ⟨_,⟨S⟩,hd⟩ := h.direct
  refine ⟨transport S T hd.weak,?_⟩
  by_cases hq : s = .Cstar ∨ s = .Dstar
  · obtain ⟨_,⟨S'⟩,hd'⟩ := h.dual hq
    exact transport S' T' hd'.weak
  exact reciprocal_weak S T' (fun e ↦ hq (.inl e)) (fun e ↦ hq (.inr e)) hψ hd

end Directional

end BMSZ.Theory.GoodIntegral
