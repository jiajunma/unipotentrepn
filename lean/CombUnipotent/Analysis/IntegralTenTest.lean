import CombUnipotent.Analysis.IntegralTenTotal
import CombUnipotent.Analysis.SymplecticRallisCompact

/-! # The same two-step lift for the geometric and global cycle comparisons -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

universe u

variable {K L G D : Type*} [Group K] [Group L] [Group G] [Group D]
  [TopologicalSpace K] [TopologicalSpace D] [MeasurableSpace K] [MeasurableSpace G]
  {dk : Measure K} {dg : Measure G}
  {i : K →* L} {j : G →* L} {ι : D →* L}
  {E : Type u} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  {F : Type*} [AddCommGroup F] [Module ℂ F] {α : G → Pairing E F}
  {U : Type} [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  {σ : L → U →L[ℂ] U} {a b : Three} {m n : MarkedCycle} {A : WeakAC.{u} D}

/-- The ambient test space and the concrete quotient it presents.
Both comparisons refer to this quotient, including the character in the output. -/
structure Tested (dg : Measure G) (dk : Measure K) (i : K →* L) (j : G →* L)
    (ι : D →* L) (A : WeakAC.{u} D) (α : G → Pairing E F)
    (σ : L → U →L[ℂ] U) (a b : Three) (m n : MarkedCycle) where
  V : Type
  [vadd : AddCommGroup V]
  [vmod : Module ℂ V]
  [vtop : TopologicalSpace V]
  pair : Pairing U V
  dual : L → V →L[ℂ] V
  ready : CompactAverages dk i σ dual pair
  X : Type u
  [xadd : AddCommGroup X]
  [xmod : Module ℂ X]
  [xuni : UniformSpace X]
  [xgroup : IsUniformAddGroup X]
  [xpoly : PolynormableSpace ℂ X]
  [xfirst : FirstCountableTopology X]
  [xcomplete : CompleteSpace X]
  out : D → X →L[ℂ] X
  strong : ∀ x, Continuous fun g ↦ out g x
  presents : Presents dg α pair (σ ∘ j) (σ ∘ ι) out
  upper : a.bounded m ∧ b.bounded n
  cycle : A.has out (forget b.integral)

attribute [instance] Tested.vadd Tested.vmod Tested.vtop Tested.xadd Tested.xmod
  Tested.xuni Tested.xgroup Tested.xpoly Tested.xfirst Tested.xcomplete

def Tested.of_quotient {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    {B : Pairing U V} {τ : L → V →L[ℂ] V}
    {X : Type u} [AddCommGroup X] [Module ℂ X] [UniformSpace X] [IsUniformAddGroup X]
    [PolynormableSpace ℂ X] [FirstCountableTopology X] [CompleteSpace X]
    (S : Submodule ℂ X) {t : D → (X ⧸ S) →L[ℂ] (X ⧸ S)}
    (hc : CompactAverages dk i σ τ B) (hs : ∀ x, Continuous fun g ↦ t g x)
    (hp : Presents dg α B (σ ∘ j) (σ ∘ ι) t)
    (hu : a.bounded m ∧ b.bounded n) (ha : A.has t (forget b.integral)) :
    Tested dg dk i j ι A α σ a b m n := by
  have := polynormable_quotient S
  have := first_quotient S
  let : UniformSpace (X ⧸ S) := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup (X ⧸ S) := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace (X ⧸ S) := QuotientAddGroup.completeSpace_right X S.toAddSubgroup
  exact {V := V, pair := B, dual := τ, ready := hc, X := X ⧸ S, out := t, strong := hs,
         presents := hp, upper := hu, cycle := ha}

end BMSZ.Analysis.SectionTen
