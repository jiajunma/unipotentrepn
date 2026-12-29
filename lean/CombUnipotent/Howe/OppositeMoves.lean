import CombUnipotent.Howe.OppositeChart
import CombUnipotent.Analysis.IntegralFockCross
import CombUnipotent.Analysis.IntegralCompactMoves

/-!
# Compact exchange with the two reversed polynomial rings

The new pullbacks use the two scaled chart maps, so the old source
operator must be checked over these rings. Compare evaluations at the
two moment maps. The target operator itself becomes the source action.
-/

noncomputable section
namespace BMSZ.AC.Model
open Module Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped TensorProduct

variable {V W X G H ι : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [Group G] [Group H] [Fintype ι]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P}
  [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
  {Y U Z' : Type} [AddCommGroup Y] [Module ℂ Y] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z'] [Module ℂ Z']

open Complex (I)
open MvPolynomial
variable (Z : Model s t α β b)

include Z

theorem exchanged_source (k : H) :
    ∃ q : Module.End ℂ (ι → ℂ),
      (∀ z, (I • α) (q z) = howeAction (1,t.rep k⁻¹) ((I • α) z)) ∧
      Pull (b.move k) q (t.vacuum k) := by
  obtain ⟨q,hq,h⟩ := Z.actions.target k
  refine ⟨q,fun z ↦ ?_,h⟩
  rw [LinearMap.smul_apply,LinearMap.smul_apply,Z.chart.adj,Z.chart.adj,hq,
    P.bilAdjoint_howeAction Q (t.compact _).1 Q.isometryGroup.one_mem,map_smul]

theorem exchanged_target (g : G) :
    ∃ q : Module.End ℂ (ι → ℂ),
      (∀ z, (I • α) (q z) = howeAction (s.rep g⁻¹,1) ((I • α) z)) ∧
      Pull (a g) q (s.vacuum g) := by
  obtain ⟨q,hq,h⟩ := Z.actions.source g
  refine ⟨q,fun z ↦ ?_,h⟩
  rw [LinearMap.smul_apply,LinearMap.smul_apply,Z.chart.adj,Z.chart.adj,hq,
    P.bilAdjoint_howeAction Q P.isometryGroup.one_mem (s.compact _).1,map_smul]

theorem exchange_smul (g : G) (r : Poly W) (p : Pol ι) :
    letI := (pullback (I • β) (I • α)).toAlgebra
    a g (r • p) = r • a g p := by
  obtain ⟨w,hw,h⟩ := Z.exchanged_target g
  have hadj := Z.exchange_chart.adj
  letI := (pullback (I • β) (I • α)).toAlgebra
  have he (z : ι → ℂ) :
      eval z (algebraMap (Poly W) (Pol ι) r) =
        ev (Q.opposite.momentRight P ((I • α) z)) r := by
    change eval z (pullback (I • β) (I • α) r) = _
    rw [← aeval_eq_eval,pullback_eval,hadj]
    rfl
  apply MvPolynomial.funext
  intro z
  rw [h,Algebra.smul_def,Algebra.smul_def,map_mul,map_mul,h,he,he,hw,
    Q.opposite.momentRight_howeAction P ((opposite_complex Q _).mpr (s.compact g⁻¹)).1
      P.isometryGroup.one_mem,mul_left_comm]
  rfl

theorem exchange_semi (g : G) (r : Poly V) (p : Pol ι) :
    letI := (pullback (I • α) (I • β)).toAlgebra
    a g (r • p) = rename (conjugate (s.rep g⁻¹)) r • a g p := by
  obtain ⟨w,hw,h⟩ := Z.exchanged_target g
  have hadj := Z.exchange_chart.adj
  letI := (pullback (I • α) (I • β)).toAlgebra
  have he (r : Poly V) (z : ι → ℂ) :
      eval z (algebraMap (Poly V) (Pol ι) r) =
        ev (Q.opposite.momentLeft P ((I • α) z)) r := by
    change eval z (pullback (I • α) (I • β) r) = _
    rw [← aeval_eq_eval,pullback_eval,hadj]
    rfl
  apply MvPolynomial.funext
  intro z
  rw [h,Algebra.smul_def,Algebra.smul_def,map_mul,map_mul,h,he,he,conjugate_eval,hw,
    Q.opposite.momentLeft_howeAction P ((opposite_complex Q _).mpr (s.compact g⁻¹)).1
      P.isometryGroup.one_mem,mul_left_comm]

def exchangeMove :
    let m := fun h p ↦ b.move h p
    letI := (pullback (I • β) (I • α)).toAlgebra
    letI := (pullback (I • α) (I • β)).toAlgebra
    TargetMove (Poly W) (Poly V) G m := by
  have h₁ := Z.actions.add
  have h₂ := Z.exchange_smul
  have h₃ := Z.exchange_semi
  have h₄ := b.commute
  letI := (pullback (I • β) (I • α)).toAlgebra
  letI := (pullback (I • α) (I • β)).toAlgebra
  exact {
    move := fun g ↦ {
      toFun := a g
      map_add' := h₁ g
      map_smul' := h₂ g }
    semi := fun g r ↦ ⟨_,h₃ g r⟩
    commute := fun g k p ↦ (h₄ k g p).symm }

end BMSZ.AC.Model
