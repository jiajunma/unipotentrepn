import CombUnipotent.AC.HCSequence
import CombUnipotent.AC.Annihilator
import CombUnipotent.Annihilator.Series

/-! # Annihilator varieties of short exact Harish-Chandra sequences -/

noncomputable section
namespace BMSZ.AC.HC
open Module Analysis.SectionTen.Moment Orbit Orbit.Levi BMSZ.Theory.Annihilator
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Counting.Continuation
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
  {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z] {M : HC s X} {N : HC s Y} {R : HC s Z}

theorem Respects.enveloping {f : X →ₗ[ℂ] Y} (h : Respects M N f)
    (a : UniversalEnvelopingAlgebra ℂ (matrixLie Q)) (x : X) :
    f (M.fibre.d a x) = N.fibre.d a (f x) := by
  let i := UniversalEnvelopingAlgebra.ι ℂ (L := matrixLie Q)
  have ha : a ∈ Algebra.adjoin ℂ (Set.range i) := by
    rw [show Algebra.adjoin ℂ (Set.range i) = ⊤ from AV.enveloping_generated (matrixLie Q)]
    trivial
  induction ha using Algebra.adjoin_induction generalizing x with
  | mem a ha =>
    obtain ⟨b,rfl⟩ := ha
    erw [M.generator,N.generator]
    exact h.lie b x
  | algebraMap c =>
    erw [AlgHom.commutes,AlgHom.commutes]
    exact map_smul f c x
  | add a b _ _ ha hb =>
    rw [map_add M.fibre.d, map_add N.fibre.d]
    change f (M.fibre.d a x + M.fibre.d b x) = N.fibre.d a (f x) + N.fibre.d b (f x)
    erw [map_add f,ha,hb]
    rfl
  | mul a b _ _ ha hb =>
    erw [map_mul,map_mul]
    change f (M.fibre.d a (M.fibre.d b x)) = N.fibre.d a (N.fibre.d b (f x))
    erw [ha,hb]

namespace Sequence
variable (e : Sequence M N R)
include e

theorem ann_left : N.fibre.ann ≤ M.fibre.ann := by
  intro a ha
  apply mem.mpr
  intro x
  apply e.inj
  erw [e.left.enveloping,map_zero]
  exact mem.mp ha _

theorem ann_right : N.fibre.ann ≤ R.fibre.ann := by
  intro a ha
  apply mem.mpr
  intro x
  obtain ⟨y,rfl⟩ := e.onto x
  exact (e.right.enveloping a y).symm.trans ((congrArg e.p (mem.mp ha y)).trans (map_zero e.p))

theorem ann_mul {a b : UniversalEnvelopingAlgebra ℂ (matrixLie Q)}
    (ha : a ∈ M.fibre.ann) (hb : b ∈ R.fibre.ann) : a * b ∈ N.fibre.ann := by
  apply mem.mpr
  intro y
  have h : N.fibre.d b y ∈ LinearMap.range e.j := by
    rw [e.exact]
    change e.p (N.fibre.d b y) = 0
    exact (e.right.enveloping b y).trans (mem.mp hb _)
  obtain ⟨x,hx⟩ := h
  erw [map_mul]
  change N.fibre.d a (N.fibre.d b y) = 0
  erw [← hx]
  exact (e.left.enveloping a x).symm.trans ((congrArg e.j (mem.mp ha x)).trans (map_zero e.j))

variable [FiniteDimensional ℂ V]

theorem av_union :
    (AV.enveloping (matrixLie Q)).av N.fibre =
    (AV.enveloping (matrixLie Q)).av M.fibre ∪ (AV.enveloping (matrixLie Q)).av R.fibre := by
  let P := AV.enveloping (matrixLie Q)
  exact Set.Subset.antisymm (P.variety_mul (fun _ ha _ hb ↦ e.ann_mul ha hb))
    (Set.union_subset (P.antitone e.ann_left) (P.antitone e.ann_right))

theorem bounded_iff {xs : DualPart} :
    N.bounded xs ↔ M.bounded xs ∧ R.bounded xs := by
  unfold bounded
  erw [e.av_union,Set.union_subset_iff]

end Sequence

end BMSZ.AC.HC
