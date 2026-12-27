import CombUnipotent.Analysis.IntegralPolarAction

/-! # Construction of stabilizer partners with the full vacuum character -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit MvPolynomial
open scoped Classical TensorProduct

variable {V W G H M : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [Group G] [Group H]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P} {f : W →ₗ[ℂ] V}
  [AddCommGroup M] [Module (Poly V) M] [Module ℂ M] [IsScalarTower ℂ (Poly V) M]
  {u : G → M →+ M} {g : G} {k : H}

variable [FiniteDimensional ℂ W]
  {A : Type*} [AddCommGroup A] [Module ℂ A] [Module (Poly V) A] [Module (Poly W) A]
  {a : G → A → A} {b : TargetMove (Poly V) (Poly W) H a}
  {φ : A →ₗ[ℂ] ℂ}

namespace Compatible

variable (d : Compatible s u)

theorem normalizes (h : s.Matches t f g k) (r : ℂ) (l : s.stabilizer f) :
    ∃ l' : s.stabilizer f, ∀ v,
      (r • d.fibre h.inverse.centralizes) (d.joint t f l v) =
        d.joint t f l' ((r • d.fibre h.inverse.centralizes) v) := by
  let l' : s.stabilizer f := ⟨g*l.val*g⁻¹,h.normalizes l⟩
  have he : l'.val*g = g*l.val := inv_mul_cancel_right _ _
  have hv : s.vacuum l'.val = s.vacuum l.val := by
    have h' := congrArg s.vacuum he
    rw [map_mul s.vacuum l'.val g,map_mul s.vacuum g l.val,mul_comm (s.vacuum g)] at h'
    exact mul_right_cancel₀ (isUnit_iff_ne_zero.mp ((Group.isUnit g).map s.vacuum)) h'
  refine ⟨l',fun v ↦ ?_⟩
  obtain ⟨m,rfl⟩ := (multiple M (point (P.momentRight Q f)).asIdeal).mkQ_surjective v
  rw [LinearMap.smul_apply,LinearMap.smul_apply,joint_mk,map_smul,fibre_mk,fibre_mk,
    map_smul,joint_mk,hv,← d.mul l'.val g,he,d.mul]

def partner (h : s.Matches t f g k)
    (hv : ∀ z, φ (b.move k (a g z)) = (t.vacuum k * s.vacuum g) * φ z) :
    Partner b u φ (d.joint t f) k where
  g := g
  scalar := t.vacuum k * s.vacuum g
  pointwise := hv
  fibre := (t.vacuum k * s.vacuum g) • d.fibre h.inverse.centralizes
  act := fun _ ↦ rfl
  normalizes := d.normalizes h _

end Compatible

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized
