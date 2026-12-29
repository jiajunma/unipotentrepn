import CombUnipotent.Analysis.NativeRallisGraphTrace

/-! # The common graph of equivalent simple actions contains a scalar graph vector -/

noncomputable section
namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep ClassicalGroup
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two Analysis.StarExact
open Analysis.QuotientDual Analysis.OpenCell Analysis.OpenCell.Compact
open MeasureTheory hiding average
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis.CW.Images.Ordinary
open WavefrontRow.Incidence.Germs.Column
open InducedUnitary (operators)
attribute [local instance] dk_compact dk_count dk_right dk_finite dk_open dk_inv

variable {R : ClassicalGroup} {A B : Theory.Action R.G}

namespace Hecke


/-- Nonvanishing in the full group gives a usable finite space. -/
theorem test_image (b : Admitted R B) (sb : B.Simple) :
    ∃ f : tests R, Nontrivial (evaluation b f).op.range := by
  obtain ⟨f,hf⟩ := not_forall.mp (mt LinearMap.ext (nonzero R b sb))
  refine ⟨f,?_⟩
  by_contra hn
  have : Subsingleton (evaluation b f).op.range := not_nontrivial_iff_subsingleton.mp hn
  let t := (evaluation b f).op.toLinearMap
  have : FiniteDimensional ℂ t.range := (evaluation b f).finite
  have ht : t = 0 := LinearMap.ext fun x ↦
    congrArg Subtype.val (Subsingleton.elim (t.rangeRestrict x) 0)
  apply hf
  change FiniteTrace.tr t = 0
  have e := FiniteTrace.smul 0 t
  rw [zero_smul,← ht] at e
  exact e.trans (zero_mul _)

namespace CommonGraph

variable {N : Submodule ℂ (A.V × B.V)} (p : CommonGraph A B N)
    (a : Admitted R A) (b : Admitted R B) (sb : B.Simple)
include p a b sb

theorem right_surjective (f : tests R) :
    ∀ y : (evaluation b f).op.range, ∃ z : (p.onGraph a b f).range,
      right N z.val = y.val := by
  let S := (p.onGraph a b f).range.map (right N).toLinearMap
  have := p.onGraph_finite a b f
  have hS : IsClosed (S : Set B.V) := S.isClosed_of_finiteDimensional
  rintro ⟨_,x,rfl⟩
  have hx : (evaluation b f).op x ∈ S := (p.dense_right sb).induction_on x
    (p := fun y ↦ (evaluation b f).op y ∈ S) (hS.preimage (evaluation b f).op.continuous)
    fun y ↦ ⟨p.onGraph a b f y,⟨y,rfl⟩,rfl⟩
  obtain ⟨z,hz,he⟩ := hx
  exact ⟨⟨z,hz⟩,he⟩

theorem eigenvector (m : Theory.Action.Match A B) :
    ∃ x y c, (x,y) ∈ N ∧ x ≠ 0 ∧ c ≠ (0 : ℂ) ∧ m.f x = c • y := by
  obtain ⟨φ,hφ⟩ := test_image b sb
  let F := p.onGraph a b φ
  let T := evaluation a φ
  let U := evaluation b φ
  have : FiniteDimensional ℂ U.op.range := U.finite
  let r : F.range →ₗ[ℂ] U.op.range := (right N).toLinearMap.restrict (by
    rintro _ ⟨z,rfl⟩
    exact ⟨right N z,rfl⟩)
  have hr : Function.Surjective r := by
    intro y
    obtain ⟨z,hz⟩ := p.right_surjective a b sb φ y
    exact ⟨z,Subtype.ext hz⟩
  let v : F.range →ₗ[ℂ] U.op.range := (m.f.comp (left N)).toLinearMap.restrict (by
    rintro _ ⟨z,rfl⟩
    exact ⟨m.f (left N z),(T.intertwines U b.1 m.f m.intertwines (left N z)).symm⟩)
  obtain ⟨j,hj⟩ := r.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hr)
  obtain ⟨c,hc⟩ := Module.End.exists_eigenvalue (v.comp j)
  obtain ⟨w,he,hw⟩ := hc.exists_hasEigenvector
  have hrw : right N (j w).val = w.val :=
    congrArg Subtype.val (DFunLike.congr_fun hj w)
  let x := left N (j w).val
  have hx : (x,w.val) ∈ N := by
    rw [← hrw]
    exact (j w).val.prop
  have hn : x ≠ 0 := by
    intro h
    rw [h] at hx
    exact hw (Subtype.ext (p.snd _ hx))
  have he' : m.f x = c • w.val :=
    congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp he)
  refine ⟨x,w.val,c,hx,hn,?_,he'⟩
  intro hz
  rw [hz,zero_smul] at he'
  exact hn (m.top.injective (he'.trans (map_zero m.f).symm))

end CommonGraph

end Hecke
end OscillatorChoice.Rallis.CW.Images.Ordinary
end BMSZ.Theory.GoodIntegral
