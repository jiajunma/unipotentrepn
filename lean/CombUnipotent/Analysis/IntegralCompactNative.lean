import CombUnipotent.Analysis.IntegralCompactPrimitive
import CombUnipotent.Analysis.IntegralFockNative

/-! # The real-form conditions for a native extension of a classical group -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.PolynomialImage
open Module
open scoped Classical

open MeasureTheory MvPolynomial QuotientDual
open scoped ComplexConjugate

open _root_.ILS BMSZ.Orbit BMSZ.Orbit.MYD BMSZ.ClassicalSpace.PolarOrbit
open InductionStep Symplectic
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open

variable {S : Stage} {I : Type} [Fintype I] {P : Paths S.V S.G I}
  {Z : Associated.{0} (Poly S.V) S.native.K MarkedCycle}

variable {G : Type*} [Group G] {s : BMSZ.ClassicalSpace.PolarOrbit.Cover G S.space}
  {ρ : S.native.K →* G} {xs : DualPart}
  {R : Cycle.Reduced.{0} s xs MarkedCycle} {O : OrbitRanks S.V xs}

theorem native_covers (he : ∀ k : S.native.K, s.rep (ρ k) =
    (S.native.defining.data.rep k.val).val) :
    Cycle.Covers s ρ := by
  intro A hA
  obtain ⟨g,hg⟩ := S.native.cover.onto (S.matrix.rep.symm ⟨A,hA.1⟩)
  have heq : (S.matrix.rep (S.native.cover.proj g)).val = A := by
    rw [hg,MulEquiv.apply_symm_apply]
  have hk : g ∈ S.native.K := by
    change (S.matrix.rep (S.native.cover.proj g)).val ∈ S.space.compactGroup
    rwa [heq]
  exact ⟨⟨g,hk⟩,(he _).trans heq⟩

theorem native_matrix (he : ∀ k : S.native.K, s.rep (ρ k) =
    (S.native.defining.data.rep k.val).val)
    (hv : Continuous fun k ↦ s.vacuum (ρ k)) :
    RealMatrix s ρ := by
  refine ⟨native_covers he,fun k ↦ ?_,continuous_pi fun a ↦ ?_,hv⟩
  · rw [he]
    exact k.prop
  · let L := LinearMap.toMatrix S.space.polarBasis S.space.polarBasis
    have h := (a.comp L.symm.toLinearMap).continuous_of_finiteDimensional.comp
      (S.native.native.continuous.comp (S.native.cover.cont.comp
        (continuous_subtypeVal (p := (· ∈ S.native.K)))))
    have hm (k : S.native.K) :
        (a.comp L.symm.toLinearMap) (S.matrix.matrix (S.native.cover.proj k.val)) =
          coords s ρ k a := by
      change a (L.symm (L (S.matrix.rep (S.native.cover.proj k.val)).val.toLinearMap)) =
        a (s.rep (ρ k)).toLinearMap
      rw [LinearEquiv.symm_apply_apply,he]
      rfl
    simpa only [Function.comp_def,hm] using h

end BMSZ.Analysis.SectionTen.Moment.PolynomialImage
