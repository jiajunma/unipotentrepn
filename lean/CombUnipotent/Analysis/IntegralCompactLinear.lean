import CombUnipotent.Analysis.IntegralCompactProfiles

/-! # Linearity of principal symbols from linear coefficients of the paths -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.PolynomialImage
open Module
open scoped Classical

open MeasureTheory MvPolynomial QuotientDual
open scoped ComplexConjugate

open BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit OrbitFibre
variable {V G K : Type*} [AddCommGroup V] [Module ℂ V] [Group G] [Group K]
  {Q : ClassicalSpace V} {s : PolarOrbit.Cover G Q} {ρ : K →* G}
variable {U H I : Type*} [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  [Group H] [Fintype I] {t : H →* (U →L[ℂ] U)} {P : Paths V H I} {i : K →* H}
  {F : Layers V U}
  (hF : Layers.Good P i t F)

def LinearPaths (P : Paths V H I) :=
  ∃ b : Coordinate V →ₗ[ℂ] I → ℂ, ∀ a, b a = P.coeff a

include hF in
theorem act_linear (hc : LinearPaths P) :
    ∃ A : Coordinate V →ₗ[ℂ] Module.End ℂ U, ∀ a, A a = F.act a := by
  obtain ⟨b,hb⟩ := hc
  obtain ⟨B,hB⟩ := hF.differential
  let T := ∑ j, ((LinearMap.proj j).comp b).smulRight (B.atLine j)
  refine ⟨T,fun a ↦ ?_⟩
  rw [← hB,Differential.act]
  simp only [T,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.comp_apply,hb]
  rfl

include hF in
theorem symbol_linear (hc : LinearPaths P) :
    ∃ A : Coordinate V →ₗ[ℂ] Module.End ℂ F.Gr,
      ∀ a (x : F.Gr), MvPolynomial.X (R := ℂ) a • x = A a x := by
  obtain ⟨L,hL⟩ := act_linear hF hc
  let A : Coordinate V →ₗ[ℂ] Module.End ℂ F.Gr := {
    toFun := F.symbol
    map_add' a b := by
      apply LinearMap.ext
      intro x
      obtain ⟨z,rfl⟩ := F.lower.mkQ_surjective x
      rw [LinearMap.add_apply,F.symbol_mk,F.symbol_mk,F.symbol_mk,← map_add]
      apply congrArg F.lower.mkQ
      apply Subtype.ext
      funext n
      cases n with
      | zero => exact (zero_add _).symm
      | succ n =>
        change F.act (a+b) (z.val n) = F.act a (z.val n) + F.act b (z.val n)
        rw [← hL,← hL,← hL,map_add,LinearMap.add_apply]
    map_smul' c a := by
      apply LinearMap.ext
      intro x
      obtain ⟨z,rfl⟩ := F.lower.mkQ_surjective x
      rw [RingHom.id_apply,LinearMap.smul_apply,F.symbol_mk,F.symbol_mk,← map_smul]
      apply congrArg F.lower.mkQ
      apply Subtype.ext
      funext n
      cases n with
      | zero => exact (smul_zero _).symm
      | succ n =>
        change F.act (c • a) (z.val n) = c • F.act a (z.val n)
        rw [← hL,← hL,map_smul,LinearMap.smul_apply] }
  exact ⟨A,F.X_smul⟩

end BMSZ.Analysis.SectionTen.Moment.PolynomialImage
