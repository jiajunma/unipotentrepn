import CombUnipotent.AC.OrbitFiniteCover
import CombUnipotent.AC.SliceAlgebra
import CombUnipotent.Moment.Orbit

/-! # Orbits on the closed points of the slice
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module Analysis.SectionTen.Moment OrbitFibre.Regular OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped Classical
open BMSZ.AC.Orbit

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    {Q : ClassicalSpace V} (s : Cover G Q)

theorem point_orbit {F B : Type} [Field F] [CommRing B] [Algebra F B]
    (ρ : G →* (B →ₐ[F] B)) (e : B →ₐ[F] F) :
    homogeneous (fun g ↦ ρ g) (Set.range fun g ↦ e.comp (ρ g)) := by
  have mul (g k : G) : e.comp (ρ (g*k)) =
      (e.comp (ρ g)).comp (ρ k) := by
    rw [map_mul]
    rfl
  constructor
  · rintro _ ⟨g,rfl⟩ k
    exact ⟨g*k,mul g k⟩
  rintro _ ⟨g,rfl⟩ _ ⟨k,rfl⟩
  exact ⟨g⁻¹*k,by rw [← mul,mul_inv_cancel_left]⟩

theorem point_transform (x : Q.p) (g : G) :
    (Affine.evaluate x).comp (Affine.action s g) =
      Affine.evaluate ⟨_,Q.conj_mem_p (s.compact g⁻¹) x.prop⟩ :=
  AlgHom.ext fun a ↦ Affine.translate_apply s g a x

theorem lift_conjugacy (x y : Q.p) (hy : y.val ∈ BMSZ.Moment.Mode.graded.orbit Q x.val) :
    ∃ g : G, Affine.evaluate y = (Affine.evaluate x).comp (Affine.action s g) := by
  obtain ⟨a,ha,h⟩ := hy
  obtain ⟨g,rfl⟩ := s.onto a ha
  refine ⟨g⁻¹,?_⟩
  rw [point_transform]
  apply congrArg (@Affine.evaluate V _ _ Q)
  apply Subtype.ext
  change y.val = (s.rep (g⁻¹)⁻¹).conj x.val
  rw [inv_inv,h]

theorem point_power (x : Q.p) (n : ℕ) (hx : x.val ^ n = 0) (g : G) :
    ∃ y : Q.p, y.val ^ n = 0 ∧ Affine.evaluate y = (Affine.evaluate x).comp (Affine.action s g) := by
  refine ⟨⟨_,Q.conj_mem_p (s.compact g⁻¹) x.prop⟩,?_,(point_transform s x g).symm⟩
  change ((s.rep g⁻¹).conjAlgEquiv ℂ x.val) ^ n = 0
  rw [← map_pow,hx,map_zero]

end BMSZ.AC.Rees
