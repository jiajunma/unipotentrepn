import CombUnipotent.Theory.WavefrontHistoryRefine
import CombUnipotent.Theory.WavefrontVectorRegistered

/-! # Registration on the normalized induced action with computed source -/

noncomputable section
namespace BMSZ.Theory
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS
open Analysis Analysis.SectionTen Analysis.SectionTen.Moment
open Analysis.SectionTen.Moment.Cycle Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.SectionTen.InductionStep BMSZ.Moment.Signed OrbitFibre OrbitFibre.Polarized
open scoped Classical

namespace WavefrontRow

variable {A U R : InductionStep.ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {i k : Cases s xs} (Z : Weak.Diagrams A U R s xs q i) (u : Z.family.Coordinates k)
  {X Y : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  {π : A.G →* (X →L[ℂ] X)} {ρ : U.G →* (Y →L[ℂ] Y)}
  {v : ILS.MarkedCycle}
  (ha : (assignment (Z.phase k).source (DualPart.momentDescent xs (q.1+q.2))).has π v)

/-- Use the filtration of the preceding marked class. Only the real target
cycle and a good filtration of the target action must be registered. -/
def TargetRegistration (D : LocalData) (ρ : U.G →* (Y →L[ℂ] Y)) : Prop :=
  ∃ (n : real_target u) (M : Layers U.V Y)
    (g : Layers.Good (U.native.paths (Z.phase i).target.finite) U.native.K.subtype ρ M),
    model Z u (fromSource Z u ha n M g) ∈ D.parabolics

variable {D : LocalData}

theorem TargetRegistration.of_matrix (hm : MatrixSupport Z u ρ)
    (reg : ∃ n : real_target u, model Z u (onMatrix Z u ha hm n) ∈ D.parabolics) :
    TargetRegistration Z u ha D ρ := by
  obtain ⟨n,r⟩ := reg
  exact ⟨n,hm.choose,hm.choose_spec.1,r⟩

theorem TargetRegistration.comparisons [hSchmidVilonen : Fact (LocalData.SchmidVilonenOn D)]
    [hWavefrontInduction : Fact (LocalData.WavefrontInductionOn D)] [T2Space X] [ContinuousSMul ℂ X]
    (hv : v ∈ MYD.fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
    (t : TargetRegistration Z u ha D ρ) :
    ∃ p : Pair Z u π ρ, p.source = source_classes u v ∧
      (model Z u p).SchmidVilonen ∧ (model Z u p).Barbasch := by
  obtain ⟨n,M,g,r⟩ := t
  refine ⟨fromSource Z u ha n M g,rfl,⟨?_,(hSchmidVilonen.out _ r).2⟩,
    hWavefrontInduction.out _ r⟩
  exact source_comparison Z u ha hv _ rfl

section
variable {A : Stage} {U R : InductionStep.ClassicalGroup} {s : Kind}
    {xs : DualPart} {q : Signs} {i k : Cases s xs}
    (T : Weak.Diagrams A.toClassicalGroup U R s xs q i) (c : T.family.Coordinates k)
    {B : Smooth A} {N : ClassicalGroup.Sections U} {ψ : c.frame.native.large →* ℂ}
    (h : (assignment (T.phase k).source (DualPart.momentDescent xs (q.1+q.2))).has B.π A.cycle)

theorem TargetRegistration.representative (r : Result B)
    (t : TargetRegistration T c h D N.τ) (w : VectorSection c ψ B.π N) :
    Representative T c D B ψ := by
  obtain ⟨n,M,g,hr⟩ := t
  exact Representative.of_model r (fromSource T c h n M g) hr w

end

end WavefrontRow
end BMSZ.Theory
