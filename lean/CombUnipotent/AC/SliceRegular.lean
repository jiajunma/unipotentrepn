import CombUnipotent.AC.SliceAlgebra

/-! # Local algebraicity of the action on the slice coordinate ring -/

noncomputable section
namespace BMSZ.AC.Affine
open Module Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open scoped Classical TensorProduct

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
  {M : Type} [AddCommGroup M] [Module ℂ M]

open MvPolynomial

/-- The linearity relations hold after passing to the slice. -/
def coordinate (Q : ClassicalSpace V) : Coordinate V →ₗ[ℂ] RingOf Q where
  toFun l := restrict Q (X l)
  map_add' a b := by
    apply point_ext
    intro x
    rw [map_add,eval_restrict,eval_restrict,eval_restrict]
    simp [ev]
  map_smul' c a := by
    apply point_ext
    intro x
    rw [RingHom.id_apply,map_smul,eval_restrict,eval_restrict]
    simp [ev]

variable [FiniteDimensional ℂ V]

theorem conjugate_regular (s : Cover G Q) (l : Coordinate V) :
    MatrixMap s (fun g ↦ conjugate (s.rep g⁻¹) l) := by
  let B : Module.End ℂ V →ₗ[ℂ] Module.End ℂ V →ₗ[ℂ] Coordinate V :=
    LinearMap.mk₂ ℂ (fun r u ↦
      l.comp ((LinearMap.llcomp ℂ V V V r).comp ((LinearMap.llcomp ℂ V V V).flip u)))
      (by intro r q u; ext; simp [LinearMap.add_comp])
      (by intro c r u; ext; simp [LinearMap.smul_comp])
      (by intro r u v; ext; simp [LinearMap.comp_add])
      (by intro c r u; ext; simp [LinearMap.comp_smul])
  have he (g : G) : conjugate (s.rep g⁻¹) l =
      B (s.rep g⁻¹).toLinearMap (s.rep g).toLinearMap := by rw [map_inv]; rfl
  simp only [he]
  exact MatrixMap.pair B (MatrixMap.matrix s).inv (MatrixMap.matrix s)

theorem orbit_polynomial (s : Cover G Q) (p : Poly V) :
    MatrixMap s (fun g ↦ action s g (restrict Q p)) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [action_restrict,rename_C]; exact MatrixMap.constant _
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    have h : MatrixMap s (fun g ↦ action s g (restrict Q (X i))) := by
      simp only [action_restrict,rename_X]
      exact (conjugate_regular s i).post (coordinate Q)
    simp only [map_mul]
    exact MatrixMap.pair (LinearMap.mul ℂ _) hp h

theorem regular (s : Cover G Q) :
    Regular (CoverRing.ring s) (fun g ↦ (action s g).toLinearMap) := by
  apply Mixed.local_of_rational
  intro a
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ (vanish Q) a
  obtain ⟨P,hP,he⟩ := orbit_polynomial s p
  exact ⟨_,P,OrbitFibre.Regular.Expression.constant 0,hP,fun g ↦ by rw [he,zero_add]; rfl⟩

end BMSZ.AC.Affine
