import CombUnipotent.Theory.GoodOriginGraded

/-! # Filtration, symbol and compact action of a quadratic line -/

noncomputable section

namespace BMSZ.Theory.GoodOrigin
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open Analysis.SectionTen Analysis.SectionTen.Moment
open GoodTower GoodCoinvariant GoodParameter
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalSpace ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized
open _root_.ACResult _root_.ILS Orbit.MYD

theorem scalar (V X : Type) [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
    (p : Poly V) (z : (layers V X).Gr) : p • z = Moment.ev 0 p • z := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [Moment.ev,MvPolynomial.eval_C]
    have := tower V X
    exact IsScalarTower.algebraMap_smul (Poly V) c z
  | add p q a b => rw [add_smul,a,b,map_add,add_smul]
  | mul_X p a _ =>
    rw [mul_smul,Layers.X_smul,symbol,smul_zero,map_mul,Moment.ev,MvPolynomial.eval_X,
      map_zero,mul_zero,zero_smul]

variable {S : Stage} {Y : Smooth S} (u : InductionStep.Line Y)
  (h : ∀ g, u.character.val g * u.character.val g = 1)
  (d : S.toClassicalGroup.CoverData)

theorem action (g : S.G) (z : Y.E) : Y.π g z = u.character.val g • z := by
  apply u.coord.injective
  rw [u.equivariant,map_smul,smul_eq_mul]

include u h d

theorem constant (j) (r : ℝ) (z : Y.E) :
    Y.π ((S.native.paths d.finite).line j r) z = z := by
  rw [action u,show r = r/2 + r/2 by ring,PolynomialImage.doubles S d.finite,
    map_mul,h,one_smul]

theorem good : Layers.Good (S.native.paths d.finite) S.native.K.subtype (⇑Y.π)
    (layers S.V Y.E) := by
  have := Module.Finite.of_surjective u.coord.symm.toLinearEquiv.toLinearMap
    u.coord.symm.surjective
  refine ⟨fun x ↦ by rw [map_one]; rfl,fun g h x ↦ by rw [map_mul]; rfl,?_,?_,
    fun n ↦ inferInstance,fun x _ ↦ ⟨1,Submodule.mem_top⟩,finite _ _⟩
  · refine ⟨⟨fun _ ↦ 0,?_⟩,?_⟩
    · intro j x f
      simp only [constant u h d,LinearMap.zero_apply,map_zero]
      exact hasDerivAt_const _ _
    · funext a
      simp [Moment.Differential.act,layers]
  · rintro (_|n) k z hz
    · rw [Layers.start,Submodule.mem_bot] at hz ⊢
      rw [hz,map_zero]
    · exact Submodule.mem_top

theorem compact_action (k : S.native.K) (z : (layers S.V Y.E).Gr) :
    (good u h d).compact k z = u.character.val k • z := by
  obtain ⟨w,rfl⟩ := (layers S.V Y.E).lower.mkQ_surjective z
  apply (identification S.V Y.E).injective
  rw [map_smul,evaluate]
  exact action u k (w.val 1)

end BMSZ.Theory.GoodOrigin
