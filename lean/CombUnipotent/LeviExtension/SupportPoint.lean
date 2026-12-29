import CombUnipotent.LeviExtension.MiddleLocus

/-! # Nonvanishing of a top weak cycle and visibility of the residual orbit -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment
open Analysis.SectionTen.HarishChandra Analysis.StarExact.Decay
open GoodIntegral.Generation GoodOscillator
open scoped Classical

open Module Orbit ClassicalSpace Isotropic Cycle.Stabilizer.FamilyBounds
attribute [local instance] jointModule joint_tower

open Cycle Cycle.Stabilizer BMSZ.Orbit.MYD BMSZ.Orbit.SYD _root_.ILS
open BMSZ.ClassicalSpace.PolarOrbit OrbitFibre OrbitFibre.Polarized
open BMSZ.Cayley.KS

variable {S U A : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {i k : Cases s xs} (Z : Weak.Diagrams S U A s xs q i) (u : Z.family.Coordinates k)
  {X Y : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  {ρ : U.G →* (Y →L[ℂ] Y)}
  {F : Layers S.V X} {M : Layers U.V Y} {v : MarkedCycle}

variable {π : S.G →* (X →L[ℂ] X)}
  {ys : DualPart} {c : BMSZ.Orbit.SYD.Cycle} {d : S.CoverData}

/-- A nonzero summed weak cycle detects an actual matrix of the
specified column type. The fibre computation includes all powers
of the orbit ideal. -/
theorem support_point (h : (Weak.actual d ys).has π c) (hn : c ≠ 0) :
    ∃ T ∈ Weak.variety d π, HasColumns T ys := by
  obtain ⟨L,f,r⟩ := Weak.rank_of_actual d ys h
  obtain ⟨T,hT,hp⟩ := OrbitRanks.visible _ _ r hn
  exact ⟨T,⟨L,f,hp⟩,hT⟩

/-- The same matrix is present on every good source filtration. -/
theorem support_on_every [SeparatingDual ℂ X] (h : (Weak.actual d ys).has π c)
    (hn : c ≠ 0) :
    ∃ T, HasColumns T ys ∧ ∀ L : Layers S.V X,
      Layers.Good (S.native.paths d.finite) S.native.K.subtype π L →
        T ∈ Weak.matrices (A := S) L := by
  obtain ⟨T,ht,hT⟩ := support_point h hn
  refine ⟨T,hT,fun L g ↦ ?_⟩
  rwa [← Weak.variety_eq (d := d) g]

/-- Thus the frame variety for this actual orbit lies in the full
saturation of the smaller associated variety plus the nilradical. -/
theorem saturation_of_visible (h : (Weak.actual d ys).has π c) (hn : c ≠ 0) :
    Counting.inducedVariety U.space U.sig.kind u.split.flag ys [finrank ℂ u.split.flag] ⊆
      @closure _ (Zariski.topology (Module.End ℂ U.V))
        (Weak.saturation (flag u) (middle_equiv u) (Weak.variety d π)) := by
  obtain ⟨T,ht,hT⟩ := support_point h hn
  refine induced_subset (flag u) (middle_equiv u) _ _ ht hT ?_
  obtain ⟨L,f,hf⟩ := ht
  exact Weak.middle_skew u (Weak.supported_in_p (d := d) f hf).1

end BMSZ.Theory.LeviExtension
