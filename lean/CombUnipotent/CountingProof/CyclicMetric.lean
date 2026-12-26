import CombUnipotent.CountingProof.WeylExchange
import CombUnipotent.CountingProof.WeylFibre

/-! # Symmetric invariant forms from a single matrix coefficient -/

noncomputable section

namespace BMSZ.Counting.Paired
open Equiv LinearMap Representation

variable {I V : Type} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] (ρ : Representation ℂ (Perm I) V) [ρ.IsIrreducible]

theorem orbit_induction {v : V} (hv : v ≠ 0)
    {P : V → Prop} (h : ∀ g, P (ρ g v)) (ha : ∀ x y, P x → P y → P (x+y))
    (hs : ∀ a : ℂ, ∀ x, P x → P (a • x)) (w : V) : P w := by
  obtain ⟨d,hd⟩ := Module.Projective.exists_dual_eq_one ℂ hv
  simpa only [LinearMap.smulRight_apply,hd,one_smul] using
    end_induction ρ (P := fun A ↦ P (A v)) h
      (fun x y ↦ ha (x v) (y v)) (fun a x ↦ hs a (x v)) (d.smulRight w)

structure Coefficient (ρ : Representation ℂ (Perm I) V) where
  v : V
  f : Module.Dual ℂ V
  nz : f v ≠ 0
  sym : ∀ g, f (ρ g v) = f (ρ g⁻¹ v)

namespace Coefficient
variable {ρ} (c : Coefficient ρ)

omit [FiniteDimensional ℂ V] [ρ.IsIrreducible] in
theorem nonzero : c.v ≠ 0 := fun he ↦ c.nz (by rw [he,map_zero])

theorem dual_ext {d e : Module.Dual ℂ V} (h : ∀ g, d (ρ g c.v) = e (ρ g c.v)) : d = e := by
  apply LinearMap.ext
  exact orbit_induction ρ c.nonzero (P := fun v ↦ d v = e v) h
    (by intro x y hx hy; rw [map_add,map_add,hx,hy])
    (by intro a x hx; rw [map_smul,map_smul,hx])

theorem exists_dual (x : V) : ∃ d : Module.Dual ℂ V, ∀ g, d (ρ g c.v) = c.f (ρ g⁻¹ x) := by
  induction x using orbit_induction ρ c.nonzero with
  | h k =>
    refine ⟨c.f ∘ₗ ρ k⁻¹,fun g ↦ ?_⟩
    rw [comp_apply,← mul_apply_eq_comp,← map_mul,c.sym,mul_inv_rev,inv_inv,map_mul,
      mul_apply_eq_comp]
  | ha x y hx hy =>
    obtain ⟨d,hd⟩ := hx
    obtain ⟨e,he⟩ := hy
    refine ⟨d+e,fun g ↦ ?_⟩
    rw [LinearMap.add_apply,hd,he,map_add,map_add]
  | hs a x hx =>
    obtain ⟨d,hd⟩ := hx
    refine ⟨a • d,fun g ↦ ?_⟩
    rw [LinearMap.smul_apply,hd,map_smul,map_smul]

def pairing : LinearMap.BilinForm ℂ V where
  toFun x := (c.exists_dual x).choose
  map_add' x y := c.dual_ext fun g ↦ by
    rw [(c.exists_dual (x+y)).choose_spec,LinearMap.add_apply,(c.exists_dual x).choose_spec,
      (c.exists_dual y).choose_spec,map_add,map_add]
  map_smul' a x := c.dual_ext fun g ↦ by
    rw [(c.exists_dual (a • x)).choose_spec,LinearMap.smul_apply,(c.exists_dual x).choose_spec,
      map_smul,map_smul]; rfl

theorem pairing_orbit (x : V) (g : Perm I) : c.pairing x (ρ g c.v) = c.f (ρ g⁻¹ x) :=
  (c.exists_dual x).choose_spec g

theorem pairing_base (x : V) : c.pairing x c.v = c.f x := by
  simpa using c.pairing_orbit x 1

theorem base_pairing : c.pairing c.v = c.f :=
  c.dual_ext fun g ↦ (c.pairing_orbit c.v g).trans (c.sym g).symm

theorem invariant (g : Perm I) (x y : V) : c.pairing (ρ g x) (ρ g y) = c.pairing x y := by
  suffices h : c.pairing (ρ g x) ∘ₗ ρ g = c.pairing x from LinearMap.congr_fun h y
  apply c.dual_ext
  intro p
  rw [comp_apply,← mul_apply_eq_comp,← map_mul,pairing_orbit,mul_inv_rev,map_mul,
    mul_apply_eq_comp,rep_cancel',pairing_orbit]

theorem symmetric (x y : V) : c.pairing x y = c.pairing y x := by
  induction y using orbit_induction ρ c.nonzero with
  | h g =>
    rw [pairing_orbit,← c.invariant g⁻¹ (ρ g c.v) x,rep_cancel',base_pairing]
  | ha y z hy hz =>
    rw [map_add,map_add c.pairing,LinearMap.add_apply,hy,hz]
  | hs a y hy =>
    rw [map_smul,map_smul c.pairing,LinearMap.smul_apply,hy]

theorem nd : c.pairing.Nondegenerate := by
  have hn : ∀ x, (∀ y, c.pairing x y = 0) → x = 0 := by
    intro x hx
    by_contra h
    apply c.nz
    refine orbit_induction ρ h (P := fun u ↦ c.f u = 0) ?_ ?_ ?_ c.v
    · intro g
      rw [← pairing_base,← c.invariant g⁻¹ (ρ g x) c.v,rep_cancel',hx]
    · intro v w hv hw; rw [map_add,hv,hw,add_zero]
    · intro a v hv; rw [map_smul,hv,smul_zero]
  exact ⟨hn,fun x hx ↦ hn x fun y ↦ (c.symmetric _ _).trans (hx y)⟩

def metric : Metric ρ := ⟨c.pairing,c.nd,c.symmetric,c.invariant⟩

end Coefficient
end BMSZ.Counting.Paired
