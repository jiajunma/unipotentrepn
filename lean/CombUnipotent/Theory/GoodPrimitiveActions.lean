import CombUnipotent.Theory.GoodPrimitiveGroup

/-! # Vanishing of all infinitesimal directions in rank zero -/

noncomputable section

namespace BMSZ.Theory.GoodPrimitive
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open Analysis.SectionTen Analysis.SectionTen.Moment
open GoodTower GoodCoinvariant GoodParameter
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalSpace ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized
open _root_.ACResult _root_.ILS Orbit.MYD
open GoodOrigin GoodFibre
open Annihilator
open BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal

variable {S : Stage} (d : S.toClassicalGroup.CoverData) (hd : S.sig.dim ≤ 1)
  {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  (t : S.G →* (X →L[ℂ] X)) {δ : S.R →ₐ[ℂ] Module.End ℂ X}

include d hd

theorem compactFinite (x : X) : Analysis.QuotientDual.FiniteOrbit S.native.K.subtype t x := by
  have := finite d hd
  exact Module.Finite.span_of_finite ℂ (Set.finite_range _)

theorem ann : algebraicAnn S.native.K.subtype t δ = (Annihilator.ideal δ : Set S.R) := by
  ext r
  exact ⟨fun h ↦ Annihilator.mem.mpr (fun x ↦ h x (compactFinite d hd t x)),
    fun h x _ ↦ Annihilator.mem.mp h x⟩

variable [SeparatingDual ℂ X]

theorem generator (e : InductionStep.Compatible S.dirs t δ) (a : S.dirs.generators) :
    δ a.val = 0 := by
  ext x
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro f
  have hh := e a x f
  simp only [curve d hd,map_one] at hh
  rw [LinearMap.zero_apply,map_zero]
  exact hh.unique (hasDerivAt_const _ _)

theorem scalar (e : InductionStep.Compatible S.dirs t δ) (a : S.R) :
    ∃ c : ℂ, δ a = algebraMap ℂ (Module.End ℂ X) c := by
  have ha : a ∈ Algebra.adjoin ℂ S.dirs.generators := by rw [S.dirs.span]; trivial
  induction ha using Algebra.adjoin_induction with
  | mem a ha => exact ⟨0,by rw [map_zero]; exact generator d hd t e ⟨a,ha⟩⟩
  | algebraMap c => exact ⟨c,δ.commutes c⟩
  | add x y _ _ hx hy =>
    obtain ⟨c,ec⟩ := hx
    obtain ⟨b,eb⟩ := hy
    exact ⟨c+b,by rw [map_add,map_add,ec,eb]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨c,ec⟩ := hx
    obtain ⟨b,eb⟩ := hy
    exact ⟨c*b,by rw [map_mul,map_mul,ec,eb]⟩

theorem derivative (D : Moment.Differential (S.native.paths d.finite) (⇑t)) (i) :
    D.atLine i = 0 := by
  ext x
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro f
  have hh := D.deriv i x f
  simp only [path d hd,map_one] at hh
  rw [LinearMap.zero_apply,map_zero]
  exact hh.unique (hasDerivAt_const _ _)

theorem covariance :
    PolynomialImage.Covariant (shared S.toClassicalGroup) (FamilyBounds.compact d.standard.line)
      (S.native.paths d.finite) S.native.K.subtype t := by
  intro D k a x
  simp [Moment.Differential.act,derivative d hd t D]

end BMSZ.Theory.GoodPrimitive
