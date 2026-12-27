import CombUnipotent.Theory.FineMass

/-! # The compact multiplicity statistic for a fixed ambient character space -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open MeasureTheory Module
open UnitaryLift (ShortExact)
namespace FineExterior
variable {G K J : Type} [Group G] [Group K] {i : K →* G}
  {T : Action K} {U X Y : Action G}

structure Family (A : CharacterSpace G) where
  K : Type
  [group : Group K]
  [top : TopologicalSpace K]
  [tc : IsTopologicalGroup K]
  [second : SecondCountableTopology K]
  [compact : CompactSpace K]
  [meas : MeasurableSpace K]
  [borel : BorelSpace K]
  dk : Measure K
  [prob : IsProbabilityMeasure dk]
  [haar : dk.IsMulLeftInvariant]
  incl : K →* G
  reg : ∀ Z ∈ A.cw, Regular incl Z
  J : Type
  [fintype : Fintype J]
  R : J → Action K
  fd : ∀ j, FiniteDimensional ℂ (R j).V
  strong : ∀ j v, Continuous fun k ↦ (R j).act k v

attribute [instance] Family.group Family.top Family.tc Family.second Family.compact
  Family.meas Family.borel Family.prob Family.haar Family.fintype

namespace Family
variable {A : CharacterSpace G} (c : Family A) {I : Type} {σ : I → Action G}
    {w : I →₀ ℕ}

def degree (X : Action G) : ℕ := mass c.incl c.R X

def Admissible (X : Action G) : Prop :=
  ∀ j, FiniteDimensional ℂ (Hom c.incl (c.R j) X)

theorem formula (h : A.Filtration σ X w) (hf : c.Admissible X) :
    c.degree X = w.sum (fun i m ↦ m * c.degree (σ i)) :=
  decomposition c.dk c.fd c.strong c.reg h hf

theorem submodule (e : ShortExact U X Y) (hf : c.Admissible X) : c.Admissible U := by
  intro j
  let := hf j
  exact FiniteDimensional.of_injective _ (injective e c.incl (c.R j))

theorem split (e : ShortExact U X Y) (hx : X ∈ A.cw) (hy : Y ∈ A.cw)
    (hf : c.Admissible X) :
    c.degree X = c.degree U + c.degree Y :=
  additive c.dk e c.fd c.strong (c.reg _ hx) (c.reg _ hy) hf

end Family
end FineExterior

end BMSZ.Theory
