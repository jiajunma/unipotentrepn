import CombUnipotent.Analysis.OpenCellCompactTenSource

/-! # Both principal representations from the open orbit, without a choice of target Haar normalization -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical NNReal ENNReal
open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

namespace InductionStep
open BMSZ.Analysis.Positive
open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial
namespace ClassicalGroup

/-- A realization of the principal series before equipping it with a compact pairing. -/
structure Sections (R : ClassicalGroup) where
  X : Type
  [add : AddCommGroup X]
  [mod : Module ℂ X]
  [unif : UniformSpace X]
  [group : IsUniformAddGroup X]
  [sep : T2Space X]
  [comp : CompleteSpace X]
  [count : FirstCountableTopology X]
  [poly : PolynormableSpace ℂ X]
  τ : R.G →* (X →L[ℂ] X)

attribute [instance] Sections.add Sections.mod Sections.unif Sections.group Sections.sep
  Sections.comp Sections.count Sections.poly

variable {R : ClassicalGroup}

structure Sections.Dual (L : Sections R) where
  Z : Type
  [add : AddCommGroup Z]
  [mod : Module ℂ Z]
  [top : TopologicalSpace Z]
  ρ : R.G → Z →L[ℂ] Z
  Q : Pairing L.X Z
  compact : CompactSource R.dk R.native.K.subtype L.τ ρ Q

def Sections.principal (L : Sections R) (D : L.Dual) : Principal R :=
  letI := D.add
  letI := D.mod
  letI := D.top
  ⟨L.X,D.Z,L.τ,D.ρ,D.Q,D.compact⟩

variable {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {v : MarkedCycle}
variable {E V : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [AddCommGroup V] [Module ℂ V]
  {π : A.G →* (E →L[ℂ] E)} {J : Pairing E V}

namespace Family

variable (F : Family A U R s xs q)


/-- The induced representation is fixed at this point. Its dual and the
compact-pairing data will be obtained from the open-orbit argument. -/
def SectionInduction (π : A.G →* (E →L[ℂ] E)) (J : Pairing E V)
    (v : MarkedCycle) (L : Sections R) (Y : Sections U) : Prop :=
  ∃ (hL : L.Dual) (hY : Y.Dual), F.Induces π J v (L.principal hL) (Y.principal hY)

theorem section_induction (L : Sections R) (Y : Sections U)
    {Z W : Type} [AddCommGroup Z] [Module ℂ Z] [TopologicalSpace Z]
    [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
    {ρ : R.G → Z →L[ℂ] Z} {B : Pairing L.X Z} {σ : U.G → W →L[ℂ] W}
    (hL : CompactSource R.dk R.native.K.subtype L.τ ρ B)
    (h : Presents A.dg (coefficients π J) B (L.τ ∘ F.j) (L.τ ∘ F.ι) Y.τ)
    (hY : ∃ c : ℝ≥0, 0 < c ∧ ∃ C : Pairing Y.X W,
      CompactSource (c • U.dk) U.native.K.subtype Y.τ σ C)
    (hv : F.W.has Y.τ (InducedWeak s xs q v)) : F.SectionInduction π J v L Y := by
  obtain ⟨c,hc,C,hY⟩ := hY
  exact ⟨⟨Z,ρ,B,hL⟩,⟨W,σ,C,hY.unscale hc⟩,⟨h,hv⟩⟩

end Family

end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
