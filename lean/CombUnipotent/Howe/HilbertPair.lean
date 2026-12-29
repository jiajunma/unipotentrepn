import CombUnipotent.Howe.HilbertReal

/-!
# Simultaneous recovery of the two smooth representations

Both sides use the same Hilbert space. Their smooth domains are the
actual dense images. In particular these sets do not depend on the
chosen basis of the compact Lie algebra.
-/

noncomputable section
namespace BMSZ.Howe.HilbertOrbit
open Analysis Analysis.Polar.Lie Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment
open Analysis.Positive Analysis.QuotientDual Analysis.OpenCell Analysis.OpenCell.Compact
open Analysis.OpenCell.Closure Filter Topology RallisRange.SourceNorms
open Analysis.StarExact.Decay Theory.GoodSobolev
open Theta Theory.GoodIntegral.Generation Theory.GoodOscillator
open scoped Classical InnerProductSpace ComplexConjugate

variable {Q : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
variable {S : ClassicalGroup} {d : S.CoverData}
  {E V : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [AddCommGroup V] [Module ℂ V] [UniformSpace V] [IsUniformAddGroup V]
  {π : S.G →* (E →L[ℂ] E)} {σ : S.G →* (V →L[ℂ] V)} {B : Pairing E V}
  (b : Contragredient d π σ B) {j : E →L[ℂ] Q}
  (hi : Function.Injective j) (hd : DenseRange j) (hc : ExactCost π (normA j))

open Prescribed InnerProductSpace


attribute [local instance] dualHilbert
open CompactJet

def locus {G H ι : Type} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : G →* (H →L[ℂ] H)) (p : ι → ℝ → G) : Set H := {z | SmoothVector U p z}

include hi in
theorem original_locus (a : CasselmanWallach d π) (A : CartanAxes S.space S.sig) :
    locus (action hd hc) (axes d A) = Set.range j ∧
    locus (action hd hc) allLines = Set.range j :=
  ⟨Set.ext ((original a hi hd hc).vector_iff A),Set.ext (original a hi hd hc).all_iff⟩

theorem dual_locus (A : CartanAxes S.space S.sig) :
    locus (inverseAdjoint (action hd hc)) (axes d A) = Set.range (dual b hi hd hc) ∧
    locus (inverseAdjoint (action hd hc)) allLines = Set.range (dual b hi hd hc) := by
  have he (y : Q) : toDual ℂ Q y ∈ Set.range (linearDual (dual b hi hd hc)) ↔
      y ∈ Set.range (dual b hi hd hc) := by
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨x,(toDual ℂ Q).injective hx⟩
    rintro ⟨x,rfl⟩
    exact ⟨x,rfl⟩
  exact ⟨Set.ext fun y ↦ (dual_vectors _ _ y).symm.trans
    (((second hi hd hc b).vector_iff A _).trans (he y)),
    Set.ext fun y ↦ (dual_vectors _ _ y).symm.trans
      (((second hi hd hc b).all_iff _).trans (he y))⟩

include b hi in
theorem smooth_pair (A : CartanAxes S.space S.sig) :
    ∃! v : V →L⋆[ℂ] Q, (∀ x y, B x y = ⟪v y,j x⟫_ℂ) ∧
      Function.Injective v ∧ DenseRange v ∧
      (∀ g y, inverseAdjoint (action hd hc) g (v y) = v (σ g y)) ∧
      locus (action hd hc) (axes d A) = Set.range j ∧
      locus (action hd hc) allLines = Set.range j ∧
      locus (inverseAdjoint (action hd hc)) (axes d A) = Set.range v ∧
      locus (inverseAdjoint (action hd hc)) allLines = Set.range v := by
  have h := original_locus (hi := hi) hd hc b.left A
  exact ⟨dual b hi hd hc,⟨form b hi hd hc,injective b hi hd hc,dense b hi hd hc,
    adjoint_dual b hi hd hc,h.1,h.2,dual_locus b hi hd hc A⟩,
    fun v hv ↦ (dual_eq b hi hd hc hv.1).symm⟩

end BMSZ.Howe.HilbertOrbit
