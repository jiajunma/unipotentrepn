import CombUnipotent.AC.ReesScalarTypes
import CombUnipotent.AC.ReesOriginAction

/-! # Finite compact types for the ordinary two-parameter quotient
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module Analysis.SectionTen.Moment OrbitFibre
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped Classical
open Analysis.SectionTen.HarishChandra BMSZ.AC.Orbit

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    {Q : ClassicalSpace V} (s : Cover G Q)
variable {A R M : Type} [Ring A] [Ring R] [Algebra ℂ A] [Algebra ℂ R]
    [AddCommGroup M] [Module A M]
    (σ : A →ₐ[ℂ] R) (hs : Function.Surjective σ)
    (v : G →* Aˣ) (u : G →* Rˣ) (hu : ∀ g, σ (v g) = (u g : R))
    (p q : End A M)
    (hr : rationalDomain s v (ModuleCat.of A M))
variable [FiniteDimensional ℂ V]
    (a b : A) (ha : ∀ x : M, p x = a • x) (hb : ∀ x : M, q x = b • x)

include hu hr ha hb in
theorem origin_types (hK : ClassicalCover s) (hf : familyTypes a b v (ModuleCat.of A M))
    (hz : killed σ.toRingHom (ModuleCat.of A (M ⧸ (p.range ⊔ q.range)))) :
    FiniteTypes (operators u (atZero σ.toRingHom hs (ModuleCat.of A (M ⧸ (p.range ⊔ q.range))) hz)) := by
  let U := p.range ⊔ q.range
  let f := forgetMap (algebraMap ℂ A) (X := ModuleCat.of A M)
    (Y := ModuleCat.of A (M ⧸ U)) U.mkQ
  let e := identityAtZero σ hs hz
  have ht := rational_at_zero s u σ hs v hu _ hz
    (quot_member (rational_stable s v).1 hr U)
  have hq : Function.Surjective f := U.mkQ_surjective
  refine @specialize_types V G _ _ _ _ Q s A R _ _ _ _ v u
    (ModuleCat.of A M) (atZero σ.toRingHom hs _ hz) hK hr ht a b hf (e.comp f)
    ((identity_onto σ hs hz).comp hq) ?_ ?_ ?_
  · intro g x
    change e (f (linearMove v ℂ (ModuleCat.of A M) g x)) =
      linearMove u ℂ (atZero σ.toRingHom hs _ hz) g (e (f x))
    have hfg : f (linearMove v ℂ (ModuleCat.of A M) g x) =
        linearMove v ℂ (ModuleCat.of A (M ⧸ U)) g (f x) :=
      linear_move_map v (k := ℂ) (X := ModuleCat.of A M)
        (Y := ModuleCat.of A (M ⧸ U)) U.mkQ g x
    rw [hfg]
    exact identity_intertwines σ hs hz v u hu g (f x)
  · suffices ∀ x : M, U.mkQ (a • x) = 0 from fun x ↦ this x
    intro x
    rw [← ha]
    exact (Submodule.Quotient.mk_eq_zero _).mpr ((le_sup_left : p.range ≤ U) ⟨x,rfl⟩)
  · suffices ∀ x : M, U.mkQ (b • x) = 0 from fun x ↦ this x
    intro x
    rw [← hb]
    exact (Submodule.Quotient.mk_eq_zero _).mpr ((le_sup_right : q.range ≤ U) ⟨x,rfl⟩)

end BMSZ.AC.Rees
