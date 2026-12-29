import CombUnipotent.Analysis.NativeRallisSpectrumDiagonal

/-! # The common compact picture for two different scalar characters -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open Theory Theory.GoodIntegral Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open Symplectic Symplectic.Two RootDensity ActualMargins
open OscillatorChoice.Rallis Family Family.SiegelFactors OpenCell OpenCell.Compact
open StarExact.IntegralTests Topology
open CW.Images SiegelFrobenius
open scoped Classical

attribute [local instance] Two.model_poly QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_smul StarExact.full_t2
  dk_compact dk_count dk_right dk_finite dk_open dk_inv

open Diagonal.Forms SiegelResidual
attribute [local instance] dk_left locally σfinite ClassicalGroup.inv
  NativePlane.locally_small NativePlane.locally_large

open MeasureTheory QuotientDual StarExact BMSZ.Analysis.Positive
open BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds Bar
open scoped ComplexConjugate

open Theory.SiegelBarrier (Simple Stable)
open Module
namespace ScalarSpectrum
variable {R : ClassicalGroup} {Y : Sections R}

variable {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {j : Cases s xs} {u : F.Coordinates j}
  {ψ : u.frame.native.large →* ℂ} (S : ScalarSection u ψ Y)
  {V W : Submodule ℂ Y.X}

open Theory.SiegelBarrier (pair definite adjoint)


open UniformSpace

variable {Z : Sections R} {ν : u.frame.native.large →* ℂ} (B : ScalarSection u ν Z)

theorem compare_compact (h : Set.range S.compact ⊆ Set.range B.compact) :
    ∃ e : Y.X →L[ℂ] Z.X, ∀ x, B.compact (e x) = S.compact x := by
  have onto (x : Y.X) : ∃ y, B.compact y = S.compact x := h (Set.mem_range_self x)
  choose e he using onto
  let m : Y.X →ₗ[ℂ] Z.X :=
    { toFun := e
      map_add' := fun x y ↦ B.inj (by rw [he,map_add,map_add,he,he])
      map_smul' := fun c x ↦ B.inj (by rw [he,map_smul,map_smul,he]; rfl) }
  have : BaireSpace Y.X := frechet_baire _
  have hm : Continuous m := by
    apply continuous_of_graph m
    intro x y z hx hy
    apply B.inj
    have hv := (B.compact.continuous.tendsto y).comp hy
    have hw := (S.compact.continuous.tendsto x).comp hx
    rw [show B.compact (m x) = S.compact x from he x]
    exact tendsto_nhds_unique hw (hv.congr' (Filter.Eventually.of_forall fun i ↦ he (z i)))
  exact ⟨⟨m,hm⟩,he⟩

theorem identify (h : Set.range S.compact = Set.range B.compact) :
    ∃ e : Y.X ≃L[ℂ] Z.X, (∀ x, B.compact (e x) = S.compact x) ∧
      ∀ k : R.native.K, ∀ x, e (Y.τ k.val x) = Z.τ k.val (e x) := by
  obtain ⟨f,hf⟩ := compare_compact S B h.le
  obtain ⟨g,hg⟩ := compare_compact B S h.ge
  let e : Y.X ≃L[ℂ] Z.X :=
    { f with
      invFun := g
      left_inv := fun x ↦ S.inj ((hg _).trans (hf x))
      right_inv := fun x ↦ B.inj ((hf _).trans (hg x))
      continuous_toFun := f.continuous
      continuous_invFun := g.continuous }
  refine ⟨e,hf,fun k x ↦ B.inj ?_⟩
  change B.compact (f _) = B.compact (Z.τ _ (f x))
  ext1 a
  rw [hf,SiegelBarrier.shift,SiegelBarrier.shift,hf]

variable {e : Y.X ≃L[ℂ] Z.X}
    (he : ∀ k : R.native.K, ∀ x, e (Y.τ k.val x) = Z.τ k.val (e x))

include he

theorem forward (b : Y.X →L[ℂ] Z.X) (hb : ∀ g x, b (Y.τ g x) = Z.τ g (b x)) :
    Commutes Y (e.symm.toContinuousLinearMap.comp b).toLinearMap := by
  intro k x
  apply e.injective
  change e (e.symm (b _)) = e (Y.τ k.val (e.symm (b x)))
  rw [he,e.apply_symm_apply,e.apply_symm_apply,hb]

theorem backward (a : Z.X →L[ℂ] Y.X) (ha : ∀ g x, a (Z.τ g x) = Y.τ g (a x)) :
    Commutes Y (a.comp e.toContinuousLinearMap).toLinearMap := by
  intro k x
  change a (e _) = Y.τ k.val (a (e x))
  rw [he,ha]
end ScalarSpectrum
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
