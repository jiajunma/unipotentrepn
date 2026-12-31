import CombUnipotent.LeviExtension.SourceTerms
import CombUnipotent.Theory.WavefrontActual

/-! # All four weak identities on an actual source and target -/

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
  {X Y : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  {ρ : U.G →* (Y →L[ℂ] Y)}
  {F : Layers S.V X} {M : Layers U.V Y} {v : MarkedCycle}

variable {H L I R : Type} [Group H] [Group L] [Fintype I]
  [AddCommGroup R] [Module ℂ R] (b : R ≃ₗ[ℂ] u.split.flag)
  {p : S.G × H →* L} {τ : L →* (X →L[ℂ] X)} {Q : Paths R H I}
  {B : Moment.Differential Q (linearAction p τ)}
  (r : WavefrontRow.Pair Z u (restriction p τ) ρ)
  (z : ZeroSection (Z.phase k).source r.L B)

variable [IsTopologicalAddGroup Y] {D : LocalData}
    [hFamilySchmidVilonen : Fact (LocalData.FamilySchmidVilonenOn D)]
  [hTopWavefront : Fact (LocalData.TopWavefrontOn D)]
  (h : Setup s xs q)
  (w : (assignment (Z.phase k).source (DualPart.momentDescent xs (q.1+q.2))).has
    (restriction p τ) v)
  (a : SmoothModerate U ρ) (hg : InductionStep.Genuine U.native.defining ρ)
  (hi : SupportInclusion (flag u) (middle_equiv u) b r.L (Z.phase i).target ρ)
  (sv : WavefrontRow.model Z u r ∈ D.characterFamilies)
  (hw : WavefrontRow.model Z u r ∈ D.topFamilies)

include z h w a hg hi sv hw

/-- The four right hand sides use the weak class of the same
normalized induction. The marked fibre hypothesis in the diagram
calculation is derived from the actual source assignment. -/
theorem proposition_10_5 :
    ∃! y, (Weak.actual (Z.phase i).target (doubledOrbit s xs (q.1+q.2))).has ρ y ∧
      collect s xs.sum (twiceFormula s xs q) v = doubleFactor s • y := by
  have hy := (doubled Z u b r z h w a hg hi sv hw).2
  refine ⟨_,⟨hy,four_formulas (k := k) Z w h⟩,?_⟩
  intro y h'
  exact (Weak.actual _ _).equiv h'.1 hy (ContinuousLinearEquiv.refl ℂ Y) (fun _ _ ↦ rfl)

omit a hg [IsTopologicalAddGroup Y] in
/-- The charts use the same real cycles. Only the upper bound
from the joint support inclusion is needed for the domain of
the target comparison. -/
def real_cycles : Weak.RealCycles Z u (restriction p τ) ρ := by
  have hu := induced_bound (flag u) (middle_equiv u) b (row_type (F := Z.family) (k := k))
    (ranges u h).1 (h.good.descent h.part).parity (Weak.dimensions u h)
    (fun _ ↦ Weak.middle_skew u) (Weak.forgets _ _ w) z.good hi r.right
  rw [u.split.rank] at hu
  refine WavefrontRow.of_split Z u r h w (hFamilySchmidVilonen.out _ sv)
    ?_ (hTopWavefront.out _ hw)
  intro _ _
  exact hu

end BMSZ.Theory.LeviExtension
