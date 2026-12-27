import CombUnipotent.Analysis.IntegralTenTensor

/-! # Extension of an infinitesimal character to the entire smooth quotient -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

universe u
namespace InductionStep
open BMSZ.Analysis.Positive
open scoped ComplexConjugate

variable {G : Type*} [Group G] {X : Type*} [AddCommGroup X] [Module ℂ X]
  [TopologicalSpace X] {t : G →* (X →L[ℂ] X)} {B : Form X}
variable {R : Type*} [Ring R] [Algebra ℂ R] {d : R →ₐ[ℂ] Module.End ℂ X}

theorem Derived.scalar [IsTopologicalAddGroup X] [ContinuousSMul ℂ X] [BaireSpace X]
    [SeparatingDual ℂ X] (h : Derived t d)
    {E F : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
    (q : CompletedTensor E F →L[ℂ] X) (hq : Function.Surjective q)
    (a : R) (c : ℂ)
    (hp : ∀ x y, d a (q (pureTensor x y)) = c • q (pureTensor x y)) (x : X) :
    d a x = c • x := by
  obtain ⟨v,rfl⟩ := hq x
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  apply CompletedTensor.induct (P := fun v ↦ L (d a (q v)) = L (c • q v)) v
  · exact isClosed_eq ((h.weak a L).comp q.continuous)
      (L.continuous.comp (continuous_const.smul q.continuous))
  · exact fun x y ↦ congrArg L (hp x y)
  · intro x y hx hy
    rw [map_add,map_add,smul_add,map_add,map_add,hx,hy]

open Symplectic Heisenberg Heisenberg.TensorIdentification CompletedTensor
variable {H : Type*} [Group H] [TopologicalSpace G] [TopologicalSpace H]
  {E : Type u} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  {l : ℕ} {Ω : Oscillator (G × H) l} {π : H →* (E →L[ℂ] E)}
attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient
  Symplectic.Two.model_poly
variable {R' : Type*} [Ring R'] [Algebra ℂ R']
  {D : Directions G R} {D' : Directions H R'} {d : R →ₐ[ℂ] Module.End ℂ (LiftSpace Ω π)}
  {e : R' →ₐ[ℂ] Module.End ℂ E} {w : R →ₐ[ℂ] Module.End ℂ (Model l)}
  {w' : R' →ₐ[ℂ] Module.End ℂ (Model l)}

variable [PolynormableSpace ℂ E] [FirstCountableTopology E]

theorem full_baire (Ω : Oscillator (G × H) l) (π : H →* (E →L[ℂ] E)) :
    BaireSpace (LiftSpace Ω π) := by
  let : UniformSpace (LiftSpace Ω π) := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup (LiftSpace Ω π) := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace (LiftSpace Ω π) :=
    QuotientAddGroup.completeSpace_right _ (differences Ω π).toAddSubgroup
  have : FirstCountableTopology (LiftSpace Ω π) := first_quotient (differences Ω π)
  exact OpenCell.frechet_baire _

theorem scalar_full (hd : Compatible D (full Ω π) d) (he : Compatible D' π e)
    (hw : Compatible D (Symplectic.target Ω).act w) (hw' : Compatible D' (rightAction Ω) w')
    (S : Antipode D') (hi : ∀ r u, D'.curve r (-u) = (D'.curve r u)⁻¹)
    (z : R) (z' : R') (hop : w z = w' (S.op z')) (c : ℂ)
    (hc : ∀ x, e z' x = c • x) (v : LiftSpace Ω π) : d z v = c • v := by
  have : IsTopologicalAddGroup (LiftSpace Ω π) := inferInstance
  have : ContinuousSMul ℂ (LiftSpace Ω π) := inferInstance
  have : BaireSpace (LiftSpace Ω π) := full_baire _ _
  have : SeparatingDual ℂ (LiftSpace Ω π) := separates_full _ _
  let t₀ : G →* (LiftSpace Ω π →L[ℂ] LiftSpace Ω π) := full Ω π
  have h₀ : Derived t₀ d := hd.derived
  let Q : CompletedTensor E (Model l) →L[ℂ] LiftSpace Ω π := (differences Ω π).mkQL
  refine Derived.scalar h₀ Q
    (differences Ω π).mkQ_surjective z c ?_ v
  intro x y
  change d z (tensorClass Ω π x y) = c • tensorClass Ω π x y
  rw [central_on_tensor hd he hw hw' S hi z z' hop,hc,map_smul,LinearMap.smul_apply]

end InductionStep

end BMSZ.Analysis.SectionTen
