import CombUnipotent.Theory.GoodIntegralOscillatorMetric

/-! # Compact orbit of a source invariant distribution -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open

variable {S R : ClassicalGroup} {n : ℕ} {Ω : Oscillator (R.G × S.G) n}

/-- The scalar distribution at a point of the large flag variety,
on the concrete oscillator before taking coinvariants. -/
structure Functional (Ω : Oscillator (R.G × S.G) n) where
  ev : Model n →L[ℂ] ℂ
  fixed : ∀ h x, ev (Symplectic.source Ω h x) = ev x

namespace Functional

variable (D : Functional Ω)

theorem kills : relations (Symplectic.source Ω) ≤ D.ev.ker := by
  refine Submodule.topologicalClosure_minimal _ ?_ D.ev.isClosed_ker
  apply Submodule.span_le.mpr
  rintro _ ⟨h,x,rfl⟩
  apply LinearMap.mem_ker.mpr
  change D.ev (_-_) = 0
  rw [map_sub,D.fixed,sub_self]

def value : Space Ω →L[ℂ] ℂ :=
  (relations (Symplectic.source Ω)).liftQL D.ev D.kills

theorem value_mk (v : Model n) : D.value (proj (Symplectic.source Ω) v) = D.ev v := rfl

def compact : Space Ω →ₗ[ℂ] C(R.native.K,ℂ) where
  toFun x := ⟨fun k ↦ D.value (residual Ω k.val x),
    D.value.continuous.comp ((trivial_strong Ω x).comp continuous_subtypeVal)⟩
  map_add' x y := ContinuousMap.ext fun k ↦ by
    change D.value (residual Ω k.val (x+y)) = _ + _
    rw [map_add,map_add]
    rfl
  map_smul' c x := ContinuousMap.ext fun k ↦ by
    change D.value (residual Ω k.val (c • x)) = c • _
    rw [map_smul,map_smul]
    rfl

theorem continuous_compact : Continuous D.compact := by
  let : UniformSpace (Space Ω) := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup (Space Ω) := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace (Space Ω) := complete Ω
  have : BaireSpace (Space Ω) := frechet_baire _
  apply continuous_of_graph
  intro x y z hx hy
  apply ContinuousMap.ext
  intro k
  have hv := ((ContinuousMap.evalCLM ℂ (M := ℂ) k).continuous.tendsto y).comp hy
  exact tendsto_nhds_unique (((D.value.comp (residual Ω k.val)).continuous.tendsto x).comp hx) hv

def view : Space Ω →L[ℂ] C(R.native.K,ℂ) := ⟨D.compact,D.continuous_compact⟩

theorem apply (x : Space Ω) (k : R.native.K) :
    D.view x k = D.value (residual Ω k.val x) := rfl

theorem apply_mk (v : Model n) (k : R.native.K) :
    D.view (proj (Symplectic.source Ω) v) k =
      D.ev ((Symplectic.target Ω).act k.val v) := rfl

end Functional
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
