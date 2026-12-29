import CombUnipotent.LeviExtension.BaseImage
import Mathlib.RingTheory.Finiteness.Subalgebra

/-! # Translation and conjugation on the polynomial coordinates -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open MeasureTheory Module Analysis Analysis.OpenCell

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]

variable {I : Type} (q : I → C(K,ℂ))

omit [Group K] [IsTopologicalGroup K] [CompactSpace K] in
theorem star_closed (hs : ∀ i, star (q i) ∈ polynomials q) :
    ∀ f ∈ polynomials q, star f ∈ polynomials q := by
  intro f hf
  induction hf using Algebra.adjoin_induction with
  | mem _ h =>
    obtain ⟨i,rfl⟩ := h
    exact hs i
  | algebraMap c =>
    exact (polynomials q).algebraMap_mem (star c)
  | add f g _ _ hf hg =>
    rw [star_add]
    exact (polynomials q).add_mem hf hg
  | mul f g _ _ hf hg =>
    rw [star_mul]
    exact (polynomials q).mul_mem hg hf

omit [CompactSpace K] in
theorem left_mul (k : K) (f g : C(K,ℂ)) : left K k (f*g) = left K k f * left K k g :=
  ContinuousMap.ext fun _ ↦ rfl

omit [CompactSpace K] in
theorem invariant (hl : ∀ i k, left K k (q i) ∈ polynomials q) :
    ∀ k f, f ∈ polynomials q → left K k f ∈ polynomials q := by
  intro k f hf
  induction hf using Algebra.adjoin_induction with
  | mem _ h =>
    obtain ⟨i,rfl⟩ := h
    exact hl i k
  | algebraMap c => exact (polynomials q).algebraMap_mem c
  | add f g _ _ hf hg =>
    rw [map_add]
    exact (polynomials q).add_mem hf hg
  | mul f g _ _ hf hg =>
    rw [left_mul]
    exact (polynomials q).mul_mem hf hg

omit [CompactSpace K] in
theorem finite_in (U : Submodule ℂ C(K,ℂ)) (hu : U.FG)
    (f : C(K,ℂ)) (hf : ∀ k, left K k f ∈ U) :
    FiniteDimensional ℂ (Howe.orbit (left K) f) := by
  have := Module.Finite.of_fg hu
  apply Submodule.finiteDimensional_of_le (S₂ := U)
  apply Submodule.span_le.mpr
  rintro _ ⟨k,rfl⟩
  exact hf k

omit [CompactSpace K] in
theorem locally_finite (hq : ∀ i, FiniteDimensional ℂ (Howe.orbit (left K) (q i))) :
    ∀ f ∈ polynomials q, FiniteDimensional ℂ (Howe.orbit (left K) f) := by
  intro f hf
  induction hf using Algebra.adjoin_induction with
  | mem _ h =>
    obtain ⟨i,rfl⟩ := h
    exact hq i
  | algebraMap c =>
    exact finite_in _ (Submodule.fg_span_singleton (R := ℂ)
      (algebraMap ℂ C(K,ℂ) c)) _ (fun k ↦ Submodule.subset_span rfl)
  | add f g _ _ hf hg =>
    apply finite_in _ ((Module.Finite.iff_fg.mp hf).sup (Module.Finite.iff_fg.mp hg))
    intro k
    rw [map_add]
    exact Submodule.add_mem_sup (Howe.orbit_mem _ _ _) (Howe.orbit_mem _ _ _)
  | mul f g _ _ hf hg =>
    apply finite_in _ ((Module.Finite.iff_fg.mp hf).mul (Module.Finite.iff_fg.mp hg))
    intro k
    rw [left_mul]
    exact Submodule.mul_mem_mul (Howe.orbit_mem _ _ _) (Howe.orbit_mem _ _ _)

end BMSZ.Theory.LeviExtension.CompactBase
