import CombUnipotent.AC.ReesFamilyGrading
import CombUnipotent.AC.ReesSliceDegree
import CombUnipotent.AC.ReesRestrictionZero
import CombUnipotent.AC.SliceRegular
import CombUnipotent.AC.Module

/-! # The total grading induces degree-one symbols at the unsaturated origin
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module Analysis.SectionTen.Moment OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {Q : ClassicalSpace V}
variable {A R M : Type} [Ring A] [Ring R] [Algebra ℂ A] [Algebra ℂ R]
    [AddCommGroup M] [Module A M]
    (σ : A →ₐ[ℂ] R) (hs : Function.Surjective σ) (p q : End A M)
    (a b : A) (ha : ∀ x : M, p x = a • x) (hb : ∀ x : M, q x = b • x)
    (D : Q.g →ₗ[ℂ] A) (ι : Affine.RingOf Q →ₐ[ℂ] R)

include ha hb in
theorem origin_grading
    (hz : killed σ.toRingHom (ModuleCat.of A (M ⧸ (p.range ⊔ q.range))))
    (hι : ∀ l, ι (Affine.coordinate Q l) = σ (D (HC.direction Q l)))
    (hd : familyGrading a b D M) :
    positiveDegrees ι (atZero σ.toRingHom hs (ModuleCat.of A (M ⧸ (p.range ⊔ q.range))) hz) := by
  let U := p.range ⊔ q.range
  let Y := atZero σ.toRingHom hs (ModuleCat.of A (M ⧸ U)) hz
  let f := forgetMap (algebraMap ℂ A) (X := ModuleCat.of A M)
    (Y := ModuleCat.of A (M ⧸ U)) U.mkQ
  let π := (identityAtZero σ hs hz).comp f
  letI := Module.compHom M (algebraMap ℂ A)
  letI := Module.compHom Y (algebraMap ℂ R)
  have hπ : Function.Surjective π :=
    (identity_onto σ hs hz).comp (show Function.Surjective f from U.mkQ_surjective)
  obtain ⟨E,he,hp,hq,hD⟩ := hd
  refine graded_quotient (X := M) (Y := Y) π hπ
    (fun x ↦ a • x) (fun x ↦ b • x)
    (fun l x ↦ D (HC.direction Q l) • x)
    (fun l y ↦ ι (Affine.coordinate Q l) • y) ?_ ?_ ?_ ?_
    E he hp hq (fun l ↦ hD _)
  · intro x
    change U.mkQ (a • x) = 0
    rw [← ha]
    exact (Submodule.Quotient.mk_eq_zero _).mpr ((le_sup_left : p.range ≤ U) ⟨x,rfl⟩)
  · intro x
    change U.mkQ (b • x) = 0
    rw [← hb]
    exact (Submodule.Quotient.mk_eq_zero _).mpr ((le_sup_right : q.range ≤ U) ⟨x,rfl⟩)
  · intro x hx
    have hu : x ∈ U := (Submodule.Quotient.mk_eq_zero U).mp hx
    obtain ⟨_,⟨y,rfl⟩,_,⟨z,rfl⟩,e⟩ := Submodule.mem_sup.mp hu
    exact ⟨y,z,by rw [← ha,← hb,e]⟩
  · intro l x
    rw [hι]
    exact (map_smul U.mkQ (D (HC.direction Q l)) x).trans
      (smul_zero_action σ.toRingHom hs hz (D (HC.direction Q l)) (U.mkQ x)).symm

end BMSZ.AC.Rees
