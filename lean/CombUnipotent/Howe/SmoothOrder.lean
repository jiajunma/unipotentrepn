import CombUnipotent.Howe.CompactDual
import CombUnipotent.Howe.CompactSourceUnitary
import CombUnipotent.Howe.SmoothRowHead
import CombUnipotent.Analysis.NativeUnit

/-!
# Bounded smooth objects on the actual group

The order is tested on the entire representation and one actual
smooth contragredient. There is no choice of vectors or restriction
to the compact-finite vectors in its definition. The same estimate
passes to an isomorphic object and to any unitary character twist.
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open scoped Classical

open Analysis (Kind Pairing CompletedTensor Model)
open Analysis.QuotientDual Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.Positive Analysis.Symplectic Analysis.RootDensity Orbit
open Analysis.Positive.ClassicalRoots
open Construction RowCharacters

variable {G : Type} [Group G] {U V : Action G}

theorem unitary_pull (m : Action.Match U V) (h : Unitarizable V) :
    Unitarizable U := by
  obtain ⟨D,hd⟩ := hilbert_iff.mp h
  let W : HilbertMap U := {
    E := D.E
    embed := D.embed.comp m.f
    invariant := by
      intro g x y
      rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,m.intertwines,
        m.intertwines,D.invariant]
      rfl }
  exact W.unitarizable (hd.comp m.top.injective)

theorem unitary_match (m : Action.Match U V) :
    Unitarizable U ↔ Unitarizable V :=
  ⟨unitary_pull (TypeAPacket.inverse m),unitary_pull m⟩

def HasOrder {A : ClassicalGroup} (d : A.CoverData) (X : Action A.G) (μ : ℝ) : Prop :=
  ∃ (Y : Action A.G) (J : Pairing X.V Y.V), Contragredient d (operators X) (operators Y) J ∧
    Bounded A.native.geometry A.sig.kind.mult μ A.native.profile (operators X) J

variable {A : ClassicalGroup} {d : A.CoverData} {X Z : Action A.G} {μ : ℝ}

theorem HasOrder.pull (m : Action.Match X Z) (h : HasOrder d Z μ) : HasOrder d X μ := by
  obtain ⟨Y,J,b,hb⟩ := h
  let L := J.comp m.f.toLinearMap
  let e : PairedEquiv (operators X) (operators Y) L (operators Z) (operators Y) J :=
    ⟨equivalence m,ContinuousLinearEquiv.refl ℂ _,fun _ _ ↦ rfl,m.intertwines,fun _ _ ↦ rfl⟩
  have q : CasselmanWallach d (operators X) :=
    b.left.transport (equivalence (TypeAPacket.inverse m)) (intertwines _)
  refine ⟨Y,L,⟨q,b.right,?_⟩,e.pull_bound hb⟩
  refine ⟨b.pairing.continuous.comp ((m.f.continuous.comp continuous_fst).prodMk continuous_snd),
    ?_,?_,?_⟩
  · intro x hx
    exact m.top.injective ((b.pairing.left _ hx).trans (map_zero m.f).symm)
  · intro y hy
    apply b.pairing.right
    intro z
    obtain ⟨x,rfl⟩ := m.onto z
    exact hy x
  · intro g x y
    change J (m.f x) (Y.act g y) = J (m.f (X.act g⁻¹ x)) y
    rw [m.intertwines]
    exact b.pairing.adjoint g _ _

theorem order_match (m : Action.Match X Z) :
    HasOrder d X μ ↔ HasOrder d Z μ :=
  ⟨HasOrder.pull (TypeAPacket.inverse m),HasOrder.pull m⟩

theorem HasOrder.twist (χ : UnitaryCharacter A.G) (h : HasOrder d X μ) :
    HasOrder d (GoodTower.twist χ.val X) μ := by
  obtain ⟨Y,J,b,hb⟩ := h
  exact ⟨GoodTower.twist χ.inverse.val Y,J,b.twist χ,(χ.bounded (operators X) J).mpr hb⟩

end BMSZ.Howe.SmoothTower
