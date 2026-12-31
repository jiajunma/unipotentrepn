import CombUnipotent.Theory.WavefrontPairTransport
import CombUnipotent.Theory.WavefrontInputs
import CombUnipotent.Analysis.OpenCellCompactTenInduction

/-! # Transport from one comparison between two realizations -/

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

open InductionStep.ClassicalGroup

/-- At one flag the two comparisons may come from an existing registration
or from proofs on the given pair of actions. -/
inductive Provenance (D : LocalData) (J : ParabolicModel) : Prop where
  | registered (reg : J ∈ D.parabolics)
  | proved (sv : J.SchmidVilonen) (ind : J.Barbasch)

theorem Provenance.comparisons {D : LocalData} [hSchmidVilonen : Fact (LocalData.SchmidVilonenOn D)]
    [hWavefrontInduction : Fact (LocalData.WavefrontInductionOn D)] {J : ParabolicModel}
    (t : Provenance D J) : J.SchmidVilonen ∧ J.Barbasch := by
  cases t with
  | registered reg => exact ParabolicModel.comparisons reg
  | proved sv ind => exact ⟨sv,ind⟩

/-- One representative suffices. Both actions may be realized
in different spaces on the integral side. -/
def Represented (D : LocalData) (π : A.G →* (X →L[ℂ] X)) (ρ : U.G →* (Y →L[ℂ] Y)) : Prop :=
  ∃ (S : Sections A) (T : Sections U) (p : Pair Z u S.τ T.τ),
    Provenance D (model Z u p) ∧ Quadratic S.τ π ∧ Quadratic T.τ ρ

variable {π : A.G →* (X →L[ℂ] X)} {ρ : U.G →* (Y →L[ℂ] Y)} {D : LocalData}

theorem Represented.self {S : Sections A} {T : Sections U}
    (p : Pair Z u S.τ T.τ) (reg : model Z u p ∈ D.parabolics) :
    Represented Z u D S.τ T.τ :=
  ⟨S,T,p,.registered reg,.refl _,.refl _⟩

theorem Represented.comparisons [hSchmidVilonen : Fact (LocalData.SchmidVilonenOn D)]
    [hWavefrontInduction : Fact (LocalData.WavefrontInductionOn D)] (q : Represented Z u D π ρ) :
    ∃ p : Pair Z u π ρ, (model Z u p).SchmidVilonen ∧ (model Z u p).Barbasch := by
  obtain ⟨S,T,p,reg,a,b⟩ := q
  obtain ⟨sv,hi⟩ := reg.comparisons
  obtain ⟨p',_,_,hv,hj⟩ := transfer_comparisons Z u p a b sv hi
  exact ⟨p',hv,hj⟩

end WavefrontRow
end BMSZ.Theory
