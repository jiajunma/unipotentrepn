import CombUnipotent.Theory.GoodOscillatorBase

/-! # Reading canonical Lie generators in the algebra used by a catalog -/

noncomputable section

namespace BMSZ.Theory.GoodOscillator
open Analysis Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Fock Analysis.SectionTen.Moment.Fock.Schrodinger
open Filter Topology
open scoped Classical InnerProductSpace

open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate
open Analysis.SectionTen Analysis.SectionTen.Moment
open GoodTower GoodCoinvariant GoodParameter
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.Heisenberg
open Analysis (CompletedTensor Model pureTensor)
open scoped ContDiff
open _root_.ACResult _root_.ILS Orbit.MYD
open GoodDifferential
attribute [local instance 100] LieRing.ofAssociativeRing

variable {S : ClassicalGroup} {B : Type} [Ring B] [Algebra ℂ B]
  (a : S.CoverData) (e : B ≃ₐ[ℂ] Envelope (realLie a))

def mapped : GoodDirections.Generators S B where
  i := (generators a).i.trans e.symm.toEquiv.toEmbedding
  span := by
    apply top_unique
    intro x _
    let H := Algebra.adjoin ℂ (Set.range ((generators a).i.trans e.symm.toEquiv.toEmbedding))
    have hx : e x ∈ Algebra.adjoin ℂ (Set.range (generators a).i) := by
      rw [(generators a).span]
      trivial
    suffices e.symm (e x) ∈ H by rwa [AlgEquiv.symm_apply_apply] at this
    refine Algebra.adjoin_induction (motive := fun r _ ↦ e.symm r ∈ H) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨y,rfl⟩
      exact Algebra.subset_adjoin ⟨y,rfl⟩
    · intro c
      rw [AlgEquiv.commutes]
      exact H.algebraMap_mem _
    · intro x y _ _ hx hy
      rw [map_add]
      exact H.add_mem hx hy
    intro x y _ _ hx hy
    rw [map_mul]
    exact H.mul_mem hx hy

def mappedRealization {D : Directions S.G B}
    (h : D = GoodDirections.Generators.dirs a (mapped a e)) : Realization S D where
  cover := a
  iso := e
  velocity := by
    subst D
    intro r
    let X : Analysis.Polar.Lie.real S.space := r.prop.choose
    have he : e.symm (inclusion (realLie a) (tangentMatrix a X)) = r.val := r.prop.choose_spec
    exact ⟨tangentMatrix a X,(e.apply_symm_apply _).symm.trans
      (congrArg e he) |>.symm,GoodDirections.velocity a X⟩

end BMSZ.Theory.GoodOscillator
