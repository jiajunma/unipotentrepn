import CombUnipotent.Theory.GoodOscillatorLinear

/-! # The Lie bracket from conjugation of continuous weak derivatives -/

noncomputable section

namespace BMSZ.Theory.GoodOscillator
open Analysis Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Fock Analysis.SectionTen.Moment.Fock.Schrodinger
open Filter Topology
open scoped Classical InnerProductSpace

open Analysis.SectionTen.InductionStep Analysis.OpenCell.Compact
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.SectionTen.Moment Analysis.Polar.Lie
open scoped Matrix.Norms.Operator
open NormedSpace
attribute [local instance 100] LieRing.ofAssociativeRing
variable {S : ClassicalGroup} (a : S.CoverData)
variable {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [PolynormableSpace ℂ E] [SeparatingDual ℂ E]
    {π : S.G →* (E →L[ℂ] E)}

omit [SeparatingDual ℂ E] in
theorem differentiating_apply {N : Type} [NormedAddCommGroup N] [NormedSpace ℝ N]
    [FiniteDimensional ℝ N] (B : N →ₗ[ℝ] E →L[ℂ] E) (L : E →L[ℂ] ℂ)
    {p : ℝ → N} {p' : N} (hp : HasDerivAt p p' 0) {u : ℝ → E} {u' : E}
    (hu : ∀ F : E →L[ℂ] ℂ, HasDerivAt (fun t ↦ F (u t)) (F u') 0) :
    HasDerivAt (fun t ↦ L (B (p t) (u t))) (L (B p' (u 0)) + L (B (p 0) u')) 0 := by
  let b := Module.finBasis ℝ N
  have e (x : N) (y : E) : L (B x y) = ∑ i, b.coord i x • L (B (b i) y) := by
    conv_lhs => rw [← b.sum_repr x]
    let F : (E →L[ℂ] E) →ₗ[ℝ] ℂ := {
      toFun Z := L (Z y)
      map_add' Z Z' := map_add L (Z y) (Z' y)
      map_smul' r Z := map_smul (L.restrictScalars ℝ) r (Z y) }
    change F (B _) = _
    rw [map_sum,map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul,map_smul]; rfl
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦
    ((b.coord i).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0:ℝ) hp).smul
      (hu (L.comp (B (b i)))))
  rw [show (fun t ↦ L (B (p t) (u t))) = _ from funext fun t ↦ e (p t) (u t),
    e p' (u 0),e (p 0) u',add_comm]
  simp only [Finset.sum_add_distrib] at hsum
  exact hsum

namespace WeakAction

variable (h : WeakAction π)

theorem bracket (X Y : tangentSpace S) (u : E) :
    operator a h (commutator a X Y) u =
      operator a h X (operator a h Y u) - operator a h Y (operator a h X u) := by
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  have he := differentiating_apply (differential a h) L (adjoint_derivative_in a X Y)
    (u := fun t ↦ π (motion a X t) u) (operator_test a h X u)
  have hv (Z) : differential a h Z = operator a h Z := rfl
  simp only [hv,conjugate,(direction a X).zero,adjoint_one,map_one] at he
  have hs := he.unique (operator_test a h X (operator a h Y u) L)
  rw [map_sub]
  exact eq_sub_of_add_eq hs

end WeakAction

end BMSZ.Theory.GoodOscillator
