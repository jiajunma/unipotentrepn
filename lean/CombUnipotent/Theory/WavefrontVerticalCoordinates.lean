import CombUnipotent.Theory.WavefrontVerticalBlock
import CombUnipotent.Theory.WavefrontGermContext

/-! # The local coordinates from one cutoff on the ambient algebra -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}

variable {L G : Type} [Group L] [Group G]
  {hp : Isotropic C P} {p : CharacterSpace.Parabolic L G}
  {A : Tests C p.source} {B : Tests C p.target} {ν : Measure (Vertical C P)}

/-- These are function-level data. In the common-cutoff case the
second projection estimate and the cutoff separation are consequences. -/
structure CommonChart (hp : Isotropic C P) (ν : Measure (Vertical C P))
    (p : CharacterSpace.Parabolic L G) (A : Tests C p.source) (B : Tests C p.target) where
  matrix : A.matrix = B.matrix.comp p.embed
  diagonal : ∀ l, Block hp (A.log l)
  J : L → ℂ
  c : Chart V → ℂ
  source : ∀ l, A.amp l = J l * c (A.log l)
  bounded : ∃ K : ℝ, 0 ≤ K ∧ ∀ l, ‖J l‖ ≤ K
  continuous : Continuous c
  small : ∀ z, ‖c z‖ ≤ 1
  unit : c =ᶠ[𝓝 0] fun _ ↦ 1
  jacobian : ∀ F : Chart V → ℂ, Continuous F → ∀ l,
    (Real.sqrt (p.modulus l) : ℂ) *
      (∫ k : p.K, ∫ n : p.N,
        let g := k.val⁻¹ * p.embed l * n.val * k.val
        B.amp g * F (B.log g) ∂p.dn ∂p.dk) =
      J l * ∫ v, c (act (A.log l) v) * F (act (A.log l) v) ∂ν

def CommonChart.coordinates (D : CommonChart hp ν p A B) : Coordinates hp ν p A B where
  matrix := D.matrix
  block l := (D.diagonal l).scale
  J := D.J
  c := D.c
  d l := D.c (A.log l)
  source := D.source
  bounded := D.bounded
  measurable := D.continuous.measurable
  left := D.small
  right _ := D.small _
  near := by
    obtain ⟨δ,hδ,he⟩ := common_cutoff hp D.unit
    exact ⟨δ,hδ,fun l _ ↦ he _ (D.diagonal l)⟩
  projection := coordinates_projection hp A.log (fun l ↦ (D.diagonal l).scale)
  jacobian := D.jacobian

attribute [local instance] compactTopology compactTopologicalGroup compactSpace compactT2
  compactCountable compactMeasurable compactBorel

def Context.of_common {s : Kind} {ys : DualPart} (a : ℕ)
    (dR : Measure (realRadical C P)) [dR.IsAddHaarMeasure]
    (F : Fourier hp (verticalMeasure (compactHaar C) dR))
    (M : Orbital hp.adapted.space ys) (N : Orbital C (induceComplex s (finrank ℂ P) ys))
    (W : LocalCharts hp (verticalMeasure (compactHaar C) dR) M N)
    (D : CommonChart hp (verticalMeasure (compactHaar C) dR) p A B) :
    Context hp s ys p where
  ν := verticalMeasure (compactHaar C) dR
  a := a
  b := radicalDimension C P
  haar := vertical_haar _ _
  fourier := F
  source := M
  target := N
  charts := W
  A := A
  B := B
  coords := D.coordinates

end BMSZ.Theory.WavefrontRow.Incidence.Germs
