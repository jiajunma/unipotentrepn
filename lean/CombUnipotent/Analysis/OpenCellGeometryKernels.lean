import CombUnipotent.Analysis.OpenCellGeometrySmoothing
import CombUnipotent.Analysis.QuotientDualMultiplicity

/-! # Stone--Weierstrass for finite translation kernels of compact matrix groups -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open Filter MeasureTheory QuotientDual Topology
open scoped ComplexConjugate

namespace Kernels
variable {K : Type*} [Group K]

def span (f : K → ℂ) := Submodule.span ℂ (Set.range fun a : K ↦ fun k ↦ f (k*a))

theorem translate (f : K → ℂ) (a : K) : (fun k ↦ f (k*a)) ∈ span f :=
  Submodule.subset_span ⟨a,rfl⟩

theorem of_finite {S : Submodule ℂ (K → ℂ)} (hS : S.FG) {f : K → ℂ}
    (h : ∀ a, (fun k ↦ f (k*a)) ∈ S) : FiniteKernel f := by
  have := Module.Finite.of_fg hS
  exact Submodule.finiteDimensional_of_le
    (show span f ≤ S from Submodule.span_le.mpr (by rintro _ ⟨a,rfl⟩; exact h a))

theorem constant (c : ℂ) : FiniteKernel (fun _ : K ↦ c) :=
  of_finite (Submodule.fg_span_singleton (R := ℂ) (fun _ : K ↦ c)) fun _ ↦
    Submodule.subset_span rfl

variable {f g : K → ℂ}

theorem add (hf : FiniteKernel f) (hg : FiniteKernel g) : FiniteKernel (f+g) := by
  have hs : (span f).FG := Module.Finite.iff_fg.mp hf
  have ht : (span g).FG := Module.Finite.iff_fg.mp hg
  exact of_finite (hs.sup ht) fun a ↦ Submodule.mem_sup.mpr
    ⟨_,translate f a,_,translate g a,rfl⟩

theorem mul (hf : FiniteKernel f) (hg : FiniteKernel g) : FiniteKernel (f*g) := by
  have hs : (span f).FG := Module.Finite.iff_fg.mp hf
  have ht : (span g).FG := Module.Finite.iff_fg.mp hg
  exact of_finite (hs.mul ht) fun a ↦ Submodule.mul_mem_mul (translate f a) (translate g a)

theorem conjugate (hf : FiniteKernel f) : FiniteKernel (star f) := by
  have hs : (span f).FG := Module.Finite.iff_fg.mp hf
  exact of_finite (hs.map (starLinearEquiv ℂ (A := K → ℂ)).toLinearMap) fun a ↦
    ⟨_,translate f a,rfl⟩

variable [TopologicalSpace K]

def algebra : StarSubalgebra ℂ C(K,ℂ) where
  carrier := {f | FiniteKernel f}
  add_mem' := fun hf hg ↦ add hf hg
  mul_mem' := fun hf hg ↦ mul hf hg
  algebraMap_mem' := constant
  star_mem' := fun hf ↦ conjugate hf

/-- One faithful continuous finite-dimensional representation suffices. -/
theorem separates {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (R : K →* Module.End ℂ V) (hi : Function.Injective R)
    (hc : ∀ (L : V →ₗ[ℂ] ℂ) v, Continuous (fun k ↦ L (R k v))) :
    (algebra (K := K)).SeparatesPoints := by
  intro x y hxy
  obtain ⟨v,hv⟩ : ∃ v, R x v ≠ R y v := by
    by_contra! h
    exact hxy (hi (LinearMap.ext h))
  obtain ⟨L,hL⟩ : ∃ L : V →ₗ[ℂ] ℂ, L (R x v) ≠ L (R y v) := by
    by_contra! h
    exact hv ((Module.evalEquiv ℂ V).injective (LinearMap.ext h))
  let T : V →ₗ[ℂ] K → ℂ := LinearMap.pi fun k ↦ L.comp (R k)
  have hf : FiniteKernel (T v) := by
    apply of_finite (Submodule.FG.of_finite (N := T.range))
    intro a
    refine ⟨R a v,?_⟩
    funext k
    change L (R k (R a v)) = L (R (k*a) v)
    rw [map_mul]
    rfl
  refine ⟨T v,⟨⟨_,hc L v⟩,hf,rfl⟩,?_⟩
  change L (R x v) ≠ L (R y v)
  exact hL

variable [CompactSpace K] [MeasurableSpace K] [OpensMeasurableSpace K] {dk : Measure K}
  [IsFiniteMeasure dk] [dk.IsOpenPosMeasure]

omit [Group K] [dk.IsOpenPosMeasure] in
theorem continuous_pair {f : K → ℂ} (hf : Continuous f) :
    Continuous (fun κ : C(K,ℂ) ↦ ∫ k, κ k * f k ∂dk) := by
  rw [continuous_iff_continuousAt]
  intro κ
  exact tendsto_integral_filter_of_dominated_convergence
    (bound := fun k ↦ (‖κ‖ + 1) * ‖f k‖)
    (F := fun φ : C(K,ℂ) ↦ fun k ↦ φ k * f k) (f := fun k ↦ κ k * f k)
    (Eventually.of_forall fun φ ↦ (φ.continuous.mul hf).aestronglyMeasurable)
    (by
      filter_upwards [continuous_norm.continuousAt
        (gt_mem_nhds (lt_add_of_pos_right ‖κ‖ one_pos))] with φ hφ
      filter_upwards with k
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((φ.norm_coe_le_norm k).trans
        (le_of_lt hφ)) (norm_nonneg _))
    ((continuous_const.mul hf.norm).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (Eventually.of_forall fun k ↦ (show Continuous fun φ : C(K,ℂ) ↦ φ k * f k from
      (continuous_eval_const k).mul continuous_const).tendsto κ)

theorem detect (hs : (algebra (K := K)).SeparatesPoints) {f : K → ℂ}
    (hf : Continuous f) (h : ∀ κ : K → ℂ, Continuous κ → FiniteKernel κ →
      (∫ k, κ k * f k ∂dk) = 0) (x : K) : f x = 0 := by
  have hm : (⟨fun k ↦ conj (f k),hf.star⟩ : C(K,ℂ)) ∈
      closure (algebra (K := K) : Set C(K,ℂ)) := by
    change _ ∈ (algebra (K := K)).topologicalClosure
    rw [ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ hs]
    trivial
  have hc := isClosed_eq (continuous_pair (dk := dk) hf) (continuous_const (y := (0:ℂ)))
  have hsub : (algebra (K := K) : Set C(K,ℂ)) ⊆ {κ : C(K,ℂ) | (∫ k, κ k * f k ∂dk) = 0} :=
    fun κ hκ ↦ h κ κ.continuous hκ
  have he := closure_minimal hsub hc hm
  change (∫ k, conj (f k) * f k ∂dk) = 0 at he
  simp_rw [mul_comm _ (f _),Complex.mul_conj,Complex.normSq_eq_norm_sq] at he
  rw [integral_complex_ofReal,Complex.ofReal_eq_zero] at he
  by_contra hx
  have hd := hf.norm.pow 2
  exact (integral_pos_of_integrable_nonneg_ne_zero (μ := dk) (x := x) hd
    (hd.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun _ ↦ sq_nonneg _) (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))).ne' he

end Kernels
end BMSZ.Analysis.OpenCell
