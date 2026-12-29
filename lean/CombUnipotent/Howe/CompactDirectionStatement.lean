import CombUnipotent.Howe.AlgebraicTraceCompact

/-!
# Compact directions shared by all algebraic actions on a cover

The topology and each lifted chart are chosen once. The same curves
differentiate the defining representation and every compatible module.
-/

noncomputable section
namespace BMSZ.AC

open Module Analysis.Polar.Lie Analysis.RootDensity Analysis.OpenCell.Compact
open ClassicalSpace ClassicalSpace.PolarOrbit Analysis.SectionTen.HarishChandra

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [FiniteDimensional ℂ V] {Q : ClassicalSpace V} (s : Cover G Q)

def CompactDirections : Prop :=
  ClassicalCover s →
    ∃ (_ : TopologicalSpace s.realCompact), IsTopologicalGroup s.realCompact ∧
      CompactSpace s.realCompact ∧ T2Space s.realCompact ∧
      SecondCountableTopology s.realCompact ∧ CompactCoordinates s ∧
      weakContinuous (definingCompact s) ∧
      (∀ (X : Type) [AddCommGroup X] [Module ℂ X] (r : G →* Module.End ℂ X),
        Rational s r → weakContinuous (r.comp s.realCompact.subtype)) ∧
      ∀ (R : Signature) (A : CartanAxes Q R),
        ∃ p : CompactIndex Q → ℝ → s.realCompact, (∀ i, Direction (p i)) ∧
          (∀ i, ProjectsTo (p i) (A.a i).val) ∧ SmallWords p ∧
          (∀ i, velocity (definingCompact s) (p i) (A.a i).val) ∧
          ∀ (X : Type) [AddCommGroup X] [Module ℂ X] (M : HC s X) i,
            velocity M.onCompact (p i) (M.realD (A.a i))

theorem compact_directions : CompactDirections s := by
  intro hs
  obtain ⟨τ,hg,hk,h₂,hc,h⟩ := hs.topology
  refine ⟨τ,hg,hk,h₂,hc,h,h.defining,fun _ _ _ _ hr ↦ hr.weak h,?_⟩
  intro R A
  obtain ⟨p,hp,he,hw⟩ := hs.axis_chart A h
  exact ⟨p,hp,he,hw,fun i ↦ (he i).defining,
    fun _ _ _ M i ↦ M.compact_velocity hs h (hp i) (A.fixed i) (he i)⟩

end BMSZ.AC
