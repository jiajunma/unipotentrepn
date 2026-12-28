import CombUnipotent.Theory.GoodIntegralCompactConjugation
import CombUnipotent.Theory.GoodIntegralUnitaryCharacters

/-! # The reciprocal principal series uses the same differential test at unitary parameters -/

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

def reciprocalSection (S : ScalarSection u ψ L) (h : ∀ p, ‖ψ p‖ = 1) :
    ScalarSection u (reciprocal ψ) (opposite L) where
  compact := conjugateMap S.compact
  inj _ _ e := S.inj (star_injective e)
  full := conjugate_full S.full (fun _ ↦ conjugate_character h _)
  formula x p b := by
    change conj (S.compact (L.τ (p.val * R.native.K.subtype b) x) 1) =
      _ * conj (S.compact x b)
    erw [S.formula x p b,map_mul,conjugate_character h]

theorem reciprocal_weak (S : ScalarSection u ψ L) (T : ScalarSection u (reciprocal ψ) L')
    (h : s ≠ .Cstar) (h' : s ≠ .Dstar) (hψ : u.frame.native.Natural ψ)
    (hd : InfinitesimalAction L.τ) : WeakOn L'.τ {d | Direction d} :=
  transport (reciprocalSection S (character_norm h h' hψ)) T (opposite_weak hd.weak)

end Directional

end BMSZ.Theory.GoodIntegral
