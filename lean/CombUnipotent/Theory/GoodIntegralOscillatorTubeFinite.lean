import CombUnipotent.Theory.GoodIntegralOscillatorTubeMatched
import CombUnipotent.Theory.FineSectionsSmooth

/-! # Continuous finite compact functions form a conjugation-stable algebra -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Tube
open FineExterior (RightFinite)

variable {K : Type} [Group K] [TopologicalSpace K]

structure FiniteFunction (f : K → ℂ) : Prop where
  cont : Continuous f
  finite : RightFinite f

namespace FiniteFunction
variable {f g : K → ℂ}

theorem constant (z : ℂ) : FiniteFunction (fun _ : K ↦ z) := by
  refine ⟨continuous_const,ℂ ∙ (fun _ : K ↦ z),inferInstance,fun _ ↦ ?_⟩
  exact Submodule.mem_span_singleton_self _

theorem add (hf : FiniteFunction f) (hg : FiniteFunction g) :
    FiniteFunction (fun k ↦ f k + g k) := by
  obtain ⟨S,hS,hs⟩ := hf.finite
  obtain ⟨T,hT,ht⟩ := hg.finite
  exact ⟨hf.cont.add hg.cont,S ⊔ T,inferInstance,fun k ↦
    Submodule.add_mem_sup (hs k) (ht k)⟩

theorem mul (hf : FiniteFunction f) (hg : FiniteFunction g) :
    FiniteFunction (fun k ↦ f k * g k) := by
  obtain ⟨S,hS,hs⟩ := hf.finite
  obtain ⟨T,hT,ht⟩ := hg.finite
  exact ⟨hf.cont.mul hg.cont,S*T,Module.Finite.iff_fg.mpr
    ((Module.Finite.iff_fg.mp hS).mul (Module.Finite.iff_fg.mp hT)),
    fun k ↦ Submodule.mul_mem_mul (hs k) (ht k)⟩

theorem conjugate (hf : FiniteFunction f) : FiniteFunction (fun k ↦ conj (f k)) := by
  obtain ⟨S,hS,hs⟩ := hf.finite
  let l : (K → ℂ) →ₗ⋆[ℂ] (K → ℂ) := (starLinearEquiv ℂ).toLinearMap
  exact ⟨hf.cont.star,S.map l,Module.Finite.iff_fg.mpr
    ((Module.Finite.iff_fg.mp hS).map l),fun k ↦ ⟨_,hs k,rfl⟩⟩

theorem character (χ : K →* ℂ) (h : Continuous χ) : FiniteFunction χ := by
  refine ⟨h,ℂ ∙ (χ : K → ℂ),inferInstance,fun k ↦ ?_⟩
  refine Submodule.mem_span_singleton.mpr ⟨χ k,?_⟩
  funext x
  rw [Pi.smul_apply,smul_eq_mul,map_mul,mul_comm]

end FiniteFunction
end OscillatorChoice.Rallis.Tube

end BMSZ.Theory.GoodIntegral
