import CombUnipotent.AC.ReesParameterScalar
import CombUnipotent.AC.ReesCompactSection
import CombUnipotent.AC.ReesTypeDescent
import CombUnipotent.AC.ReesRationalDomain

/-! # Finite compact multiplicities on a parameter quotient
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module Analysis.SectionTen.Moment OrbitFibre
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped Classical
open Analysis.SectionTen.HarishChandra BMSZ.AC.Orbit

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    [FiniteDimensional ℂ V] {Q : ClassicalSpace V} {s : Cover G Q}
variable {A R : Type} [Ring A] [Algebra ℂ A] [Ring R] [Algebra ℂ R]
    {v : G →* Aˣ} {u : G →* Rˣ} {L : ModuleCat.{0} A} {D : ModuleCat.{0} R}

theorem specialize_types (hK : ClassicalCover s)
    (hr : rationalDomain s v L) (ht : rationalDomain s u D)
    {a b : A} (hf : familyTypes a b v L)
    (q : underlying (algebraMap ℂ A) L →ₗ[ℂ] underlying (algebraMap ℂ R) D)
    (hq : Function.Surjective q)
    (he : ∀ g x, q (operators v L g x) = operators u D g (q x))
    (ha : ∀ x : L, q (a • x : L) = 0) (hb : ∀ x : L, q (b • x : L) = 0) :
    FiniteTypes (operators u D) := by
  obtain ⟨j,hj,hj'⟩ := compact_section (v := operators v L) (u := operators u D)
    hr ht hK q hq he
  let B := Algebra.adjoin ℂ ({a,b} : Set A)
  letI : Module B (underlying (algebraMap ℂ A) L) := Module.compHom L B.val.toRingHom
  have hc (r : B) : ∃ c : ℂ, ∀ x, q (r • x) = c • q x := by
    letI m : Module ℂ L := Module.compHom L (algebraMap ℂ A)
    letI tw : IsScalarTower ℂ A L := IsScalarTower.of_compHom ℂ A L
    exact @parameter_scalar L (underlying (algebraMap ℂ R) D) _ m _ _ A _ _ _ tw
      q a b ha hb r.val r.prop
  intro W _ _ _ τ
  exact types_descent (B := B) (v := operators v L) (u := operators u D) hf q hc j hj hj' τ

end BMSZ.AC.Rees
