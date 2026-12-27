import CombUnipotent.Analysis.OpenCellCompactMetaplecticDeterminant

/-! # Every lift of the middle embedding is faithful in positive metaplectic rank -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical NNReal ENNReal
open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

namespace InductionStep
open BMSZ.Analysis.Positive
open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial
namespace ClassicalGroup

open Symplectic.Two
open OpenCell Compact Diagonal.Forms

variable {S A U R : ClassicalGroup} {l m n : ℕ}
variable {D D' : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup D'] [InnerProductSpace ℝ D'] [FiniteDimensional ℝ D']
  {A₀ : A.G →* (D →L[ℝ] D)} {B₀ : U.G →* (D' →L[ℝ] D')}
  {T : R.G →* ((D × D') →L[ℝ] (D × D'))}
  (C : MatrixCoordinates A A₀) (C' : MatrixCoordinates U B₀)
  (C₀ : MatrixCoordinates R T)

open scoped InnerProductSpace
open OpenCell.Induction
variable {s : Kind} {xs : DualPart} {q : Signs} {m₀ : A.G →* U.G}
  {F : Family A U R s xs q} {k : Cases s xs}
  {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

namespace NativeMiddle
variable {C C'} (p : NativeMiddle C C')

open ClassicalSpace OrthogonalSum
variable (a : A.CoverData) (d : U.CoverData)
  (ha : A.sig.kind = .M) (hu : U.sig.kind = .M) (m : A.G →* U.G)
  (hm : ∀ g, p.Acts g (m g))

include hm ha hu a d in
theorem transfer_deck (h : A.sig.p ≠ 0)
    (g : A.G) (hg : A.native.defining.data.rep g = 1) (hne : g ≠ 1) :
    d.standard.line.value (m g) = -1 := by
  let b := d.standard.line
  have hp : Fock.Power A.sig.kind 1 1 := ⟨fun _ ↦ rfl,fun e ↦ (e ha).elim⟩
  have hc {x} (hx : x ∈ Kernel.compact A.native.defining.data.rep) :
      m x ∈ Kernel.compact U.native.defining.data.rep :=
    p.compact_middle (hm _) hx
  have hmul : Fock.Mult A.native.defining (b.value ∘ m) := by
    intro x hx y hy
    simp only [Function.comp_apply,map_mul,b.mul _ (hc hx) _ (hc hy)]
  have hs (x) (hx : x ∈ Kernel.compact A.native.defining.data.rep) :
      (b.value ∘ m) x ^ 2 = gradeDet A.native.defining x ^ (1:ℤ) := by
    rw [Function.comp_apply,b.square hu _ (hc hx),p.grade_det (hm _),zpow_one]
  have hh := Fock.force_deck a.standard.line a.standard.matched a.standard.onto _ hmul (fun e ↦ (h e).elim) hp hs ha g hg hne
  rw [zpow_one] at hh
  exact hh

include hm in
omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ D'] in
theorem middle_kernel {g} (hg : m g = 1) : A₀ g = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  apply p.j.injective
  rw [← (hm g).action,hg,map_one]
  rfl

include hm ha hu a d in
theorem faithful_positive (h : A.sig.p ≠ 0) : Function.Injective m := by
  refine (injective_iff_map_eq_one _).mpr ?_
  intro g hg
  by_contra hn
  have he := p.middle_kernel m hm hg
  have hu' := p.transfer_deck a d ha hu m hm h g ((C.kernel _).mp he) hn
  rw [hg,d.standard.line.one] at hu'
  norm_num at hu'

end NativeMiddle
end ClassicalGroup
end InductionStep
end BMSZ.Analysis.SectionTen
