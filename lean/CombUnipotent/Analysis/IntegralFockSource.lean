import CombUnipotent.Analysis.IntegralFockCompleted

/-! # Compact and Lie relations on the source in the Hausdorff quotient -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock.Analytic
open Symplectic Heisenberg MeasureTheory QuotientDual
open scoped Classical

variable {l : ℕ} {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  {V X ι J K : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  (A : Heisenberg.Oscillator (G × H) l) (r : H →* (X →L[ℂ] X))

/-- The real derivatives may be tested on either factor separately.
The inverse curve on the representation factor accounts for the minus sign. -/
def directions (v : Model l) (x : X) : Submodule ℂ (Model l × X) :=
  Submodule.span ℂ {z | ∃ γ : ℝ → H, γ 0 = 1 ∧
    (∀ L : Model l →L[ℂ] ℂ, HasDerivAt (fun u ↦ L (Symplectic.source A (γ u) v)) (L z.1) 0) ∧
    (∀ L : X →L[ℂ] ℂ, HasDerivAt (fun u ↦ L (r (γ u)⁻¹ x)) (L (-z.2)) 0)}

attribute [local instance] Two.model_poly CompletedTensor.polynormable polynormable_quotient

theorem separating_lift : SeparatingDual ℂ (Lift A r) :=
  separating_quotient (StarExact.relations_closed _)

theorem derivative_cancel {Y : Type*} [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
    [SeparatingDual ℂ Y] (q : Model l →ₗ[ℂ] X →ₗ[ℂ] Y)
    (hqc : Continuous fun z : Model l × X ↦ q z.1 z.2)
    (hqs : ∀ h v x, q (Symplectic.source A h v) x = q v (r h⁻¹ x))
    (v : Model l) (x : X) (z : Model l × X)
    (hz : z ∈ directions A r v x) : q z.1 x + q v z.2 = 0 := by
  let B : Model l × X →ₗ[ℂ] Y :=
    (q.flip x).coprod (q v)
  change B z = 0
  apply LinearMap.mem_ker.mp
  suffices h : directions A r v x ≤ B.ker from h hz
  apply Submodule.span_le.mpr
  rintro w ⟨γ,_,hv,hx⟩
  have hf : Continuous fun y ↦ q y x :=
    hqc.comp (continuous_id.prodMk (continuous_const (y := x)))
  have hg : Continuous fun y ↦ q v y :=
    hqc.comp ((continuous_const (y := v)).prodMk continuous_id)
  let f : Model l →L[ℂ] Y := ⟨q.flip x,hf⟩
  let g : X →L[ℂ] Y := ⟨q v,hg⟩
  change (f w.1 + g w.2) = 0
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  have he (u : ℝ) : (L.comp f) (Symplectic.source A (γ u) v) = (L.comp g) (r (γ u)⁻¹ x) :=
    congrArg L (hqs (γ u) v x)
  have ht := hv (L.comp f)
  simp only [he] at ht
  have hu := ht.unique (hx (L.comp g))
  rw [map_neg] at hu
  rw [map_add,map_zero]
  exact eq_neg_iff_add_eq_zero.mp hu

variable {F : Layers V X} {D₀ : Joint F ι J K} (φ : Pol ι →ₗ[ℂ] Model l)

/-- A test on the source representation and the oscillator before taking
the quotient. -/
structure SourceMatch (A : Heisenberg.Oscillator (G × H) l) (r : H →* (X →L[ℂ] X))
    (φ : Pol ι →ₗ[ℂ] Model l) (D₀ : Joint F ι J K) (i : K → H) : Prop where
  lie : ∀ j p (x : alg F), (φ (D₀.oscillator j p),(D₀.source j x).val) ∈
    directions A r (φ p) x.val
  compact : ∀ k p, φ (D₀.compact k p) = Symplectic.source A (i k) (φ p)

theorem SourceMatch.relations {i : K → H} (m : SourceMatch A r φ D₀ i)
    (hm : ∀ k (x : alg F), (D₀.move k x).val = r (i k) x.val) :
    Relations D₀ (polynomial A r φ) := by
  have := separating_lift A r
  refine ⟨fun j p x ↦ derivative_cancel A r (pure A r) (continuous_pure A r)
    (source_inv A r) (φ p) x.val (φ (D₀.oscillator j p),(D₀.source j x).val) (m.lie j p x),?_⟩
  intro k p x
  change pure A r (φ (D₀.compact k p)) (D₀.move k x).val = pure A r (φ p) x.val
  rw [m.compact,hm,source_eq]

end BMSZ.Analysis.SectionTen.Moment.Fock.Analytic
