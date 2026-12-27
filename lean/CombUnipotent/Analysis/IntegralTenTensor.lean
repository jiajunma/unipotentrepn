import CombUnipotent.Analysis.IntegralTenBalance
import CombUnipotent.Analysis.IntegralTenStep

/-! # Central action on the Hausdorff full lift on elementary tensors -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

universe u
namespace InductionStep
open BMSZ.Analysis.Positive
open scoped ComplexConjugate

open Symplectic Heisenberg Heisenberg.TensorIdentification CompletedTensor
variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  {E : Type u} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  {l : ℕ} {Ω : Oscillator (G × H) l} {π : H →* (E →L[ℂ] E)}
attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient
  Symplectic.Two.model_poly

def rightAction (Ω : Oscillator (G × H) l) : H →* (Model l →L[ℂ] Model l) where
  toFun := Symplectic.source Ω
  map_one' := ContinuousLinearMap.ext Ω.one
  map_mul' h k := by
    ext1 y
    change (Ω.atPoint (1,h*k)).op y = (Ω.atPoint (1,h)).op ((Ω.atPoint (1,k)).op y)
    rw [← Ω.mul]
    simp

def tensorClass (Ω : Oscillator (G × H) l) (π : H →* (E →L[ℂ] E)) :
    E →ₗ[ℂ] Model l →ₗ[ℂ] LiftSpace Ω π :=
  LinearMap.compr₂ CompletedTensor.pure (differences Ω π).mkQ

theorem class_continuous : Continuous fun z : E × Model l ↦ tensorClass Ω π z.1 z.2 :=
  (differences Ω π).continuous_mkQ.comp continuous_pureTensor

theorem class_invariant (h : H) (x : E) (y : Model l) :
    tensorClass Ω π (π h x) (rightAction Ω h y) = tensorClass Ω π x y := by
  let A := CompletedTensor.map (π h) (Symplectic.source Ω h)
  have hA : A (pureTensor x y) - pureTensor x y ∈ differences Ω π :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨h,_,rfl⟩)
  rw [show A (pureTensor x y) = _ from CompletedTensor.map_pure _ _ _ _] at hA
  exact (Submodule.Quotient.eq (differences Ω π)).mpr hA

theorem class_target (g : G) (x : E) (y : Model l) :
    tensorClass Ω π x ((Symplectic.target Ω).act g y) =
      full Ω π g (tensorClass Ω π x y) := by
  exact congrArg (differences Ω π).mkQ ((Symplectic.target Ω).onTensor_pure g x y).symm

theorem separates_full (Ω : Oscillator (G × H) l) (π : H →* (E →L[ℂ] E)) :
    SeparatingDual ℂ (LiftSpace Ω π) :=
  separating_quotient (relations_closed _)

variable {R R' : Type*} [Ring R] [Algebra ℂ R] [Ring R'] [Algebra ℂ R']
  {D : Directions G R} {D' : Directions H R'} {d : R →ₐ[ℂ] Module.End ℂ (LiftSpace Ω π)}
  {e : R' →ₐ[ℂ] Module.End ℂ E} {w : R →ₐ[ℂ] Module.End ℂ (Model l)}
  {w' : R' →ₐ[ℂ] Module.End ℂ (Model l)}

omit [TopologicalSpace G] [IsTopologicalAddGroup E] in
theorem Compatible.on_right {U Y : Type*}
    [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
    [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [SeparatingDual ℂ Y]
    {r : G →* (U →L[ℂ] U)} {e : R →ₐ[ℂ] Module.End ℂ U}
    {t : G →* (Y →L[ℂ] Y)} {d : R →ₐ[ℂ] Module.End ℂ Y}
    (hr : Compatible D r e) (ht : Compatible D t d)
    (B : E →ₗ[ℂ] U →ₗ[ℂ] Y) (hc : Continuous fun z : E × U ↦ B z.1 z.2)
    (hb : ∀ g x y, B x (r g y) = t g (B x y)) (a : R) (x : E) (y : U) :
    d a (B x y) = B x (e a y) := by
  have hq : Continuous fun u : U ↦ B x u := hc.comp (continuous_const.prodMk continuous_id)
  exact (hr.intertwine ht ⟨B x,hq⟩ (fun g ↦ hb g x) a y).symm

theorem central_on_tensor (hd : Compatible D (full Ω π) d) (he : Compatible D' π e)
    (hw : Compatible D (Symplectic.target Ω).act w) (hw' : Compatible D' (rightAction Ω) w')
    (S : Antipode D') (hi : ∀ r u, D'.curve r (-u) = (D'.curve r u)⁻¹)
    (z : R) (z' : R') (hop : w z = w' (S.op z')) (x : E) (y : Model l) :
    d z (tensorClass Ω π x y) = tensorClass Ω π (e z' x) y := by
  have := separates_full Ω π
  have : SeparatingDual ℂ (CompletedTensor E (Model l) ⧸
      Target.rel (fun h ↦ π h) (Symplectic.source Ω)) := separates_full Ω π
  have ht := hw.on_right hd (tensorClass Ω π) class_continuous class_target z x y
  have hb := he.balance hw' S hi (tensorClass Ω π) class_continuous class_invariant z' x y
  rw [← hop] at hb
  exact ht.trans hb.symm

end InductionStep

end BMSZ.Analysis.SectionTen
