import CombUnipotent.Analysis.IntegralPolarReynolds

/-! # Simultaneous averaging of an affine family with arbitrary linear covariance -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.OrbitFibre
open Module MvPolynomial BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit Regular
open scoped Classical TensorProduct

variable {V G E F T : Type*} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  [AddCommGroup T] [Module ℂ T] {Q : ClassicalSpace V} {s : Cover G Q}
  {f : G → E} {h : G → F}

namespace MatrixMap

theorem value (hf : MatrixMap s f) (r : Dual ℂ (G → ℂ)) :
    ∃ z : E, ∀ φ : Dual ℂ E, φ z = r (fun g ↦ φ (f g)) := by
  obtain ⟨P,hP,hp⟩ := hf
  simp only [← hp]
  clear hp
  induction hP with
  | pure p u =>
    refine ⟨r (fun g ↦ eval (Infinitesimal.point (s.rep g).toLinearMap) p) • u,fun φ ↦ ?_⟩
    simp only [map_smul]
    rw [smul_eq_mul,mul_comm,← smul_eq_mul,← map_smul]
    congr 1
    ext g
    exact mul_comm _ _
  | add _ _ hi hj =>
    obtain ⟨u,hu⟩ := hi
    obtain ⟨w,hw⟩ := hj
    refine ⟨u+w,fun φ ↦ ?_⟩
    simp only [map_add,hu,hw]
    rw [← map_add]
    rfl

theorem average [FiniteDimensional ℂ V] (hf : MatrixMap s f) :
    ∃ u : E, (∀ (φ : Dual ℂ E) (z : ℂ), (∀ g, φ (f g) = z) → φ u = z) ∧
      ∀ (g : G) (a : Module.End ℂ E), (∀ h, a (f h) = f (g*h)) → a u = u := by
  obtain ⟨r,hr,hi⟩ := reynolds s
  obtain ⟨u,hu⟩ := hf.value r
  refine ⟨u,fun φ z h ↦ ?_,fun g a ha ↦ ?_⟩
  · rw [hu]; simp only [h,hr]
  apply Fock.dual_ext
  intro φ
  change (φ.comp a) u = φ u
  simp only [hu,LinearMap.comp_apply,ha]
  exact hi _ (hf.post φ) g

theorem span_finite (hf : MatrixMap s f) : (Submodule.span ℂ (Set.range f)).FG := by
  obtain ⟨P,hP,hp⟩ := hf
  rw [← funext hp]
  clear hp
  induction hP with
  | pure p u =>
    apply (Submodule.fg_span_singleton u).of_le
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  | add _ _ hi hj =>
    apply (hi.sup hj).of_le
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    exact Submodule.mem_sup.mpr ⟨_,Submodule.subset_span (Set.mem_range_self g),
      _,Submodule.subset_span (Set.mem_range_self g),rfl⟩

end MatrixMap

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre
