import CombUnipotent.Analysis.IntegralFockJointMap
import CombUnipotent.Analysis.SymplecticFullAverages

/-! # Polynomial tensors inside the Hausdorff full lift -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock
open Symplectic Heisenberg MeasureTheory QuotientDual
open scoped Classical

namespace Analytic

variable {l : ℕ} {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  {V X ι J K : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  (A : Heisenberg.Oscillator (G × H) l) (r : H →* (X →L[ℂ] X))

abbrev Lift := CompletedTensor X (Model l) ⧸ Positive.Target.rel r (Symplectic.source A)

def pure : Model l →ₗ[ℂ] X →ₗ[ℂ] Lift A r :=
  CompletedTensor.pure.flip.compr₂ (Positive.Target.rel r (Symplectic.source A)).mkQ

theorem pure_eq (v : Model l) (x : X) :
    pure A r v x = (Positive.Target.rel r (Symplectic.source A)).mkQ (pureTensor x v) := rfl

theorem source_eq (h : H) (v : Model l) (x : X) :
    pure A r (Symplectic.source A h v) (r h x) = pure A r v x := by
  rw [pure_eq,pure_eq,← CompletedTensor.map_pure,← sub_eq_zero,← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨h,pureTensor x v,rfl⟩))

theorem source_inv (h : H) (v : Model l) (x : X) :
    pure A r (Symplectic.source A h v) x = pure A r v (r h⁻¹ x) := by
  have he : r h (r h⁻¹ x) = x := by
    change (r h * r h⁻¹) x = _
    rw [← map_mul,mul_inv_cancel,map_one]
    rfl
  have hh := source_eq A r h v (r h⁻¹ x)
  rwa [he] at hh

theorem target_eq (g : G) (v : Model l) (x : X) :
    pure A r ((Symplectic.target A).act g v) x = full A r g (pure A r v x) := by
  rw [pure_eq,pure_eq]
  change _ = (Positive.Target.rel r (Symplectic.source A)).mkQ ((Symplectic.target A).onTensor X g (pureTensor x v))
  rw [Positive.Target.onTensor_pure]

theorem continuous_pure :
    Continuous fun z : Model l × X ↦ pure A r z.1 z.2 :=
  (Positive.Target.rel r (Symplectic.source A)).continuous_mkQ.comp (continuous_pureTensor.comp continuous_swap)

variable {F : Layers V X} {D₀ : Joint F ι J K} (φ : Pol ι →ₗ[ℂ] Model l)

def polynomial : Pol ι →ₗ[ℂ] X →ₗ[ℂ] Lift A r := (pure A r).comp φ

omit [AddCommGroup X] [Module ℂ X] [IsTopologicalAddGroup X] in
theorem dense_pure {M Y Z : Type*} [TopologicalSpace M] [TopologicalSpace Y]
    (B : M → X → Y) (C : Set Y) (T : Set X) (f : Z → M)
    (hc : Continuous fun z : M × X ↦ B z.1 z.2) (hs : IsClosed C)
    (hf : DenseRange f) (ht : Dense T) (h : ∀ z x, x ∈ T → B (f z) x ∈ C)
    (v : M) (x : X) : B v x ∈ C := by
  have h₁ : Continuous fun v ↦ B v x :=
    hc.comp (continuous_id.prodMk (continuous_const (y := x)))
  apply closure_minimal _ (hs.preimage h₁) (hf v)
  rintro _ ⟨z,rfl⟩
  have h₂ : Continuous fun y ↦ B (f z) y :=
    hc.comp ((continuous_const (y := f z)).prodMk continuous_id)
  exact closure_minimal (fun y hy ↦ h z y hy) (hs.preimage h₂) (ht x)

attribute [local instance] Two.model_poly CompletedTensor.polynormable polynormable_quotient

theorem dense [PolynormableSpace ℂ X] (R : Relations D₀ (polynomial A r φ))
    (hφ : DenseRange φ) (hF : Dense (alg F : Set X)) : DenseRange R.proj := by
  let S := R.proj.range.topologicalClosure
  have hm : ∀ v x, pure A r v x ∈ S :=
    dense_pure (pure A r · ·) (S : Set (Lift A r)) _ φ (continuous_pure A r)
      R.proj.range.isClosed_topologicalClosure hφ hF
      (fun p x hx ↦ R.proj.range.le_topologicalClosure ⟨_,R.proj_value p ⟨x,hx⟩⟩)
  intro y
  obtain ⟨z,rfl⟩ := (Positive.Target.rel r (Symplectic.source A)).mkQ_surjective y
  change (Positive.Target.rel r (Symplectic.source A)).mkQ z ∈ S
  apply CompletedTensor.induct z (R.proj.range.isClosed_topologicalClosure.preimage
    (Positive.Target.rel r (Symplectic.source A)).continuous_mkQ) (fun x v ↦ hm v x)
  intro a b ha hb
  rw [map_add]
  exact S.add_mem ha hb

end Analytic
end BMSZ.Analysis.SectionTen.Moment.Fock
