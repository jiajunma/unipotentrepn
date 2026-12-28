import CombUnipotent.Theory.WavefrontSheetFlagTopology

/-! # The local symplectic input on one branch of the real incidence map -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {N : Module.End ℂ (middle C P)} {ys : DualPart} {s : Kind}
  {zs : DualPart}

variable (hp : Isotropic C P)
    (ν : Measure (Vertical C P)) (M : Orbital hp.adapted.space ys)
    (D : Orbital C (induceComplex s (finrank ℂ P) ys))

/-- Pull a test on the larger Lie algebra back along the actual compact
and nilradical variables. The measure can absorb the common Haar factor. -/
def descend (f : Chart V → ℝ) (x : Chart (middle C P)) : ℝ :=
  ∫ v, f (base hp (x,v)) ∂ν

def piece (A : Set (Submodule ℂ V)) (O : Set (Chart V)) : Set (Domain C P) :=
  {p | mark p ∈ A ∧ base hp p ∈ O}

/-- A single regular chart. The last equality is the local Liouville
change of variables, restricted to the indicated injective chart. -/
structure Sheet (hN : RealElement hp.adapted.space N) (hn : HasColumns N ys)
    (z : RealClasses C (induceComplex s (finrank ℂ P) ys))
    (A : Set (Submodule ℂ V)) (O : Set (Chart V)) : Prop where
  inverse : ∀ x ∈ O, x ∈ stratum z → ∃! Q, Q ∈ flags hp N (chart.symm x) ∧ Q ∈ A
  measurable : MeasurableSet (piece hp A O)
  base_measurable : AEMeasurable (base hp)
    (((M.μ (RealClasses.ofMatrix hN hn)).prod ν).restrict (piece hp A O))
  liouville : Measure.map (base hp)
    (((M.μ (RealClasses.ofMatrix hN hn)).prod ν).restrict (piece hp A O)) =
      (D.μ z).restrict O

/-- Local geometry only, at a single flag. There is no hypothesis on
the number of sheets or on the pushforward of the full measure. -/
def LocalCharts : Prop :=
  ∀ {N T} (hN : RealElement hp.adapted.space N) (hn : HasColumns N ys)
    (ht : RealElement C T) (hc : HasColumns T (induceComplex s (finrank ℂ P) ys)),
    ∀ Q ∈ flags hp N T, ∀ U ∈ @nhds _ (flagTopology V) Q,
    ∃ A ⊆ U, A ∈ @nhds _ (flagTopology V) Q ∧
    ∃ O ∈ 𝓝 (chart T), Sheet hp ν M D hN hn (RealClasses.ofMatrix ht hc) A O

end BMSZ.Theory.WavefrontRow.Incidence
