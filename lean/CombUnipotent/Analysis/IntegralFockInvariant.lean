import CombUnipotent.Analysis.IntegralFockAverage

/-! # Covariants of a finite module and the compact quotient -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock
open MeasureTheory Module
open scoped Classical

structure Motion (K X : Type*) [Group K] [TopologicalSpace K] [AddCommGroup X] [Module ℂ X] where
  op : K → Module.End ℂ X
  mul : ∀ k l x, op (k*l) x = op k (op l x)
  finite : ∀ x, FiniteMap fun k ↦ op k x

variable {K X Y : Type*} [Group K] [TopologicalSpace K] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y] [CompactSpace K] [MeasurableSpace K] [OpensMeasurableSpace K]
  (dk : Measure K) [IsProbabilityMeasure dk]

namespace Motion
variable (t : Motion K X)

theorem factor (S : X →ₗ[ℂ] Y) (hs : ∀ k x, S (t.op k x) = S x) (x) :
    S (mean dk t.finite x) = S x := by
  apply dual_ext
  intro L
  change (L.comp S) (mean dk t.finite x) = _
  rw [mean_formula]
  simp only [LinearMap.comp_apply,hs,integral_const,probReal_univ,one_smul]

variable [MeasurableMul K] [dk.IsMulLeftInvariant]

theorem fixed (x : X) : mean dk t.finite x = x ↔ ∀ k, t.op k x = x := by
  refine ⟨fun h k ↦ ?_,mean_fixed dk t.finite x⟩
  rw [← h]
  exact mean_invariant dk t.finite t.mul _ _

end Motion

structure PolynomialMotion (K ι : Type*) [Group K] [TopologicalSpace K]
    extends Motion K (Pol ι) where
  product : ∀ k p q, op k (p*q) = op k p * op k q
  degree : ∀ k, Degree (op k)

namespace PolynomialMotion

variable [MeasurableMul K] [dk.IsMulLeftInvariant] {ι W : Type*} (r : PolynomialMotion K ι)

def reynolds : Reynolds ι where
  avg := mean dk r.finite
  fixed := fun p ↦ (r.toMotion.fixed dk _).mpr (mean_invariant dk r.finite r.mul p)
  mul p hp q := by
    have ht := (r.toMotion.fixed dk p).mp hp
    symm
    exact mean_map dk r.finite (LinearMap.mul ℂ _ p) r.finite q (fun k ↦ by
      simp [r.product,ht])
  graded d p := mean_mem dk r.finite p.val _ (fun k ↦ r.degree k d p)

theorem fixed (p) : (r.reynolds dk).avg p = p ↔ ∀ k, r.op k p = p := r.toMotion.fixed dk _

variable [AddCommGroup W] [Module ℂ W] [Algebra (Poly W) (Pol ι)]
  [Module (Pol ι) X] [Module (Poly W) X] [IsScalarTower (Poly W) (Pol ι) X]
  [IsScalarTower ℂ (Pol ι) X] [IsNoetherian (Pol ι) X]
  (t : Motion K X) (h : ∀ k p x, t.op k (p • x) = (r.op k p) • t.op k x)

omit [IsNoetherian (Pol ι) X] in
include h in
theorem mean_smul (p : Pol ι) (x : X) (hx : ∀ k, t.op k x = x) :
    mean dk t.finite (p • x) = (r.reynolds dk).avg p • x := by
  let T : Pol ι →ₗ[ℂ] X := (LinearMap.lsmul (Pol ι) X).flip x |>.restrictScalars ℂ
  exact (mean_map dk r.finite T t.finite p (fun k ↦ by
    change r.op k p • x = t.op k (p • x)
    rw [h,hx])).symm

include h in
theorem finite_span
    {s : Finset (Pol ι)} (hs : ∀ p, (r.reynolds dk).avg p = p →
      p ∈ Submodule.span (Poly W) (s : Set (Pol ι))) :
    ∃ S : Submodule (Poly W) X, S.FG ∧ ∀ x, mean dk t.finite x ∈ S := by
  let fixedSet : Set X := {x | ∀ k, t.op k x = x}
  obtain ⟨e,he,hgen⟩ := (Submodule.fg_span_iff_fg_span_finset_subset fixedSet).mp
    (IsNoetherian.noetherian (R := Pol ι) _)
  let B : Set X := Set.image2 (fun p : Pol ι ↦ fun x : X ↦ p • x) (↑s) (↑e)
  let S := Submodule.span (Poly W) B
  refine ⟨S,Submodule.fg_def.mpr ⟨_,s.finite_toSet.image2 _ e.finite_toSet,rfl⟩,fun x ↦ ?_⟩
  have aux (y : X) (hy : y ∈ Submodule.span (Pol ι) (e : Set X)) (p : Pol ι) :
      mean dk t.finite (p • y) ∈ S := by
    induction hy using Submodule.span_induction generalizing p with
    | mem y hy =>
      rw [r.mean_smul dk t h _ _ (he hy)]
      have hp := hs _ ((r.reynolds dk).fixed p)
      generalize (r.reynolds dk).avg p = a at hp ⊢
      induction hp using Submodule.span_induction with
      | mem z hz => exact Submodule.subset_span (Set.mem_image2_of_mem hz hy)
      | zero => rw [zero_smul]; exact S.zero_mem
      | add a b _ _ ha hb => rw [add_smul]; exact S.add_mem ha hb
      | smul c a _ ha => rw [smul_assoc]; exact S.smul_mem _ ha
    | zero => rw [smul_zero,map_zero]; exact S.zero_mem
    | add a b _ _ ha hb => rw [smul_add,map_add]; exact S.add_mem (ha p) (hb p)
    | smul c a _ ha => rw [smul_smul]; exact ha _
  have ha : mean dk t.finite x ∈ fixedSet := mean_invariant dk t.finite t.mul x
  have hm : mean dk t.finite x ∈ Submodule.span (Pol ι) (e : Set X) := by
    rw [← hgen]; exact Submodule.subset_span ha
  have hp := aux _ hm 1
  rwa [one_smul,(t.fixed dk _).mpr ha] at hp

end PolynomialMotion
end BMSZ.Analysis.SectionTen.Moment.Fock
