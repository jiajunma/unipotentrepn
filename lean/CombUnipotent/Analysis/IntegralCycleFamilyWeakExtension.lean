import CombUnipotent.Analysis.IntegralCycleFamilyWeakSum

/-! # Algebraic compact action on the graded finite sum -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open InductionStep BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open MeasureTheory QuotientDual Symplectic PolynomialImage Heisenberg
open scoped Classical Fibres
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

namespace Weak

variable {V G I K N : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : PolarOrbit.Cover G Q}
  {M : I → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module (Poly V) (M i)]
  [∀ i, Module ℂ (M i)] [∀ i, IsScalarTower ℂ (Poly V) (M i)]
  [AddCommGroup N] [Module (Poly V) N] [Module ℂ N] [IsScalarTower ℂ (Poly V) N]
  (e : N ≃ₗ[Poly V] (∀ i, M i))
  (u : ∀ i, G → M i →+ M i)

/-- The action transported through the standard splitting of a finite sum. -/
def transport (g : G) : N →+ N where
  toFun x := e.symm (fun i ↦ u i g (e x i))
  map_zero' := by simp; rfl
  map_add' x y := by
    apply e.injective
    simp only [LinearEquiv.apply_symm_apply,map_add]
    funext i
    simp

omit [Group G] [∀ i, IsScalarTower ℂ (Poly V) (M i)] [IsScalarTower ℂ (Poly V) N]
  [Module ℂ N] [∀ i, Module ℂ (M i)] in
theorem transport_apply (g : G) (x : N) (i : I) :
    e (transport e u g x) i = u i g (e x i) :=
  congrFun (e.apply_symm_apply _) i

theorem map_scalar (c : ℂ) (x : N) : e (c • x) = c • e x :=
  map_smul (e.restrictScalars ℂ) _ _

theorem transport_compatible (d : ∀ i, Polarized.Compatible s (u i)) :
    Polarized.Compatible s (transport e u) where
  one x := by
    apply e.injective
    funext i
    rw [transport_apply,(d i).one]
  mul g h x := by
    apply e.injective
    funext i
    rw [transport_apply,transport_apply,transport_apply,(d i).mul]
  linear g c x := by
    apply e.injective
    funext i
    simp only [transport_apply,map_scalar,Pi.smul_apply,(d i).linear]
  semi g p x := by
    apply e.injective
    funext i
    simp only [transport_apply,map_smul,Pi.smul_apply,(d i).semi]

variable [Fintype I]

theorem transport_algebraic (d : ∀ i, Polarized.Compatible s (u i))
    (h : ∀ i, (d i).Algebraic) : (transport_compatible e u d).Algebraic := by
  intro x
  let b (i : I) := ((e.symm.restrictScalars ℂ).toLinearMap.comp (LinearMap.single ℂ M i))
  have hp (i : I) : MatrixMap s (fun g ↦ b i ((d i).twist g (e x i))) :=
    MatrixMap.post (f := fun g ↦ (d i).twist g (e x i)) (h i _) (b i)
  have he (g : G) :
      ∑ i, b i ((d i).twist g (e x i)) = (transport_compatible e u d).twist g x := by
    apply e.injective
    rw [map_sum]
    have hb (i : I) : e (b i ((d i).twist g (e x i))) =
        Pi.single i ((d i).twist g (e x i)) := e.apply_symm_apply _
    rw [Finset.sum_congr rfl (fun i _ ↦ hb i),Finset.univ_sum_single]
    funext i
    rw [Polarized.Compatible.twist_apply,Polarized.Compatible.twist_apply,
      map_scalar,Pi.smul_apply,transport_apply]
  have hs := MatrixMap.sum Finset.univ hp
  simp only [he] at hs
  exact hs

theorem extends_sum {ρ : K → G} {t : K → N →+ N} {v : ∀ i, K → M i →+ M i}
    (h : ∀ i, Cycle.Extends s ρ (v i))
    (he : ∀ i k x, e (t k x) i = v i k (e x i)) :
    Cycle.Extends s ρ t := by
  choose u hu d hd using h
  refine ⟨transport e u,?_,transport_compatible e u d,transport_algebraic e u d hd⟩
  funext k
  apply AddMonoidHom.ext
  intro x
  apply e.injective
  funext i
  rw [Function.comp_apply,transport_apply,he,← hu i]
  rfl

end Weak

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
