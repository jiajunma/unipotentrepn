import CombUnipotent.Theory.FineKernel
import CombUnipotent.Analysis.OpenCellFrechetSpace

/-! # Average a linear lift over a compact subgroup in the actual Fréchet representation -/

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
open Analysis.OpenCell.Frechet
variable [TopologicalSpace K] [IsTopologicalGroup K] [SecondCountableTopology K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (dk : Measure K) [IsProbabilityMeasure dk]

/-- Only the underlying Fréchet space and the continuous compact
action are used. No finite length or irreducibility is needed. -/
structure Regular (i : K →* G) (X : Action G) : Prop where
  poly : PolynormableSpace ℂ X.V
  count : TopologicalSpace.PseudoMetrizableSpace X.V
  complete : @CompleteSpace X.V (IsTopologicalAddGroup.rightUniformSpace _)
  action : Continuous (fun u : K × X.V ↦ X.act (i u.1) u.2)

def shifted (i : K →* G) (f : T.V →L[ℂ] X.V) (x : T.V) (k : K) : X.V :=
  X.act (i k) (f (T.act k⁻¹ x))

variable (hx : Regular i X) (ht : ∀ v, Continuous fun k ↦ T.act k v)
  (f : T.V →L[ℂ] X.V)

include hx ht in
theorem hasAverage (x : T.V) : ∃ v, Represents dk (shifted (T := T) (X := X) i f x) v := by
  let := hx.poly
  let := hx.count
  let : UniformSpace X.V := IsTopologicalAddGroup.rightUniformSpace _
  let : IsUniformAddGroup X.V := isUniformAddGroup_of_addCommGroup
  let : CompleteSpace X.V := hx.complete
  have h : Continuous (shifted (T := T) (X := X) i f x) :=
    hx.action.comp (continuous_id.prodMk (f.continuous.comp ((ht x).comp continuous_inv)))
  have u := SummableIn.of_compact (μ := dk) h (HasCompactSupport.of_compactSpace _)
  exact ⟨u.integral,u.represents⟩

include hx ht in
theorem linearAverage :
    ∃ A : T.V →ₗ[ℂ] X.V, ∀ v, Represents dk (shifted (T := T) (X := X) i f v) (A v) := by
  let := hx.poly
  choose a ha using hasAverage dk hx ht f
  refine ⟨⟨⟨a,?_⟩,?_⟩,ha⟩
  · intro x y
    apply (ha (x+y)).unique
    intro L
    refine ⟨(ha _ L).1,?_⟩
    rw [map_add,(ha x L).2,(ha y L).2,← integral_add (ha x L).1 (ha y L).1]
    simp only [shifted,map_add]
  · intro z x
    change a (z • x) = z • a x
    apply (ha (z • x)).unique
    intro L
    refine ⟨(ha _ L).1,?_⟩
    simp only [map_smul,shifted]
    rw [integral_smul,(ha x L).2]
    rfl

end FineExterior

end BMSZ.Theory
