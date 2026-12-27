import CombUnipotent.Analysis.IntegralLeviArc

/-! # The Cayley neighbourhood joins every matrix without eigenvalue -1 to the identity -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized
open BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal Graded BMSZ.Orbit.MYD _root_.ILS
open scoped Classical Topology
open Filter
universe u
variable {G V W Y : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
  {C : ClassicalSpace V} {s : PolarOrbit.Cover G C} {x : Module.End ℂ V}
  {Ω : Set ℂ} {f g : ℂ → ℂ} {a b : ℂ} {ι : Type*}


namespace CayleyArc

variable {g : isotropy C x}

def left (g : isotropy C x) (z : ℂ) : Module.End ℂ V :=
  1 + g.val.toLinearMap + z • (1 - g.val.toLinearMap)

def right (g : isotropy C x) (z : ℂ) : Module.End ℂ V :=
  1 + g.val.toLinearMap + z • (g.val.toLinearMap - 1)

def domain (g : isotropy C x) :=
  {z | LinearMap.det (left g z) ≠ 0 ∧ LinearMap.det (right g z) ≠ 0}

omit [FiniteDimensional ℂ V] in
theorem form (g : isotropy C x) (z : ℂ) (v w : V) :
    C.B (right g z v) (right g z w) = C.B (left g z v) (left g z w) := by
  have he := (C.mem_complexK.mp g.prop.1).1 v w
  simp only [left,right,LinearMap.add_apply,one_apply_eq_self,LinearMap.smul_apply,
    LinearMap.sub_apply,LinearEquiv.coe_toLinearMap,BilinForm.add_left,BilinForm.add_right,
    BilinForm.sub_left,BilinForm.sub_right,BilinForm.smul_left,BilinForm.smul_right,he]
  ring

theorem unit {p : Module.End ℂ V} : LinearMap.det p ≠ 0 ↔ Function.Bijective p := by
  rw [← isUnit_iff_ne_zero,← LinearMap.isUnit_iff_isUnit_det,Module.End.isUnit_iff]

theorem at_one (g : isotropy C x) : 1 ∈ domain g := by
  have h : Function.Bijective (fun v : V ↦ v+v) := by
    have he : (fun v : V ↦ v+v) = (fun v ↦ (2:ℂ) • v) := funext (fun v ↦ (two_smul ℂ v).symm)
    rw [he]
    exact ⟨smul_right_injective _ two_ne_zero,fun v ↦ ⟨(2:ℂ)⁻¹ • v,smul_inv_smul₀ two_ne_zero v⟩⟩
  have h₁ : left g 1 = 1+1 := by rw [left,one_smul];abel
  have h₂ : right g 1 = g.val.toLinearMap+g.val.toLinearMap := by rw [right,one_smul];abel
  change LinearMap.det (left g 1) ≠ 0 ∧ LinearMap.det (right g 1) ≠ 0
  rw [h₁,h₂,unit,unit]
  exact ⟨h,h.comp g.val.bijective⟩

theorem near_zero (h : ∀ v, g.val v = -v → v = 0) : domain g ∈ 𝓝 0 := by
  have h₀ : LinearMap.det (1 + g.val.toLinearMap) ≠ 0 := by
    rw [unit,Function.Bijective,← LinearMap.injective_iff_surjective,and_self]
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    exact h v (eq_neg_of_add_eq_zero_right hv)
  have hh (q : Module.End ℂ V) :
      ∀ᶠ z in 𝓝 (0:ℂ), LinearMap.det (1 + g.val.toLinearMap + z • q) ≠ 0 :=
    ((RationalEnd.affine Set.univ (1+g.val.toLinearMap) q).det.differentiable
      univ_mem).continuousAt.eventually_ne (by simpa)
  exact (hh _).and (hh _)

theorem exists_at {z : ℂ} (hz : z ∈ domain g) :
    ∃ r : isotropy C x, ∀ v, r.val (left g z v) = right g z v := by
  let m := LinearEquiv.ofBijective _ (unit.mp hz.1)
  let n := LinearEquiv.ofBijective _ (unit.mp hz.2)
  let u := m.symm.trans n
  have he (v) : u (left g z v) = right g z v := congrArg n (m.symm_apply_apply v)
  have hc (L : Module.End ℂ V) (h : ∀ v, L (g.val v) = g.val (L v)) :
      ∀ v, L (u v) = u (L v) := by
    intro v
    obtain ⟨w,hw⟩ := (unit.mp hz.1).surjective v
    rw [← hw,he,show L (left g z w) = left g z (L w) by
      simp only [left,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sub_apply,
        one_apply_eq_self,map_add,map_smul,map_sub,LinearEquiv.coe_toLinearMap,h],he]
    simp only [right,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.sub_apply,
      one_apply_eq_self,map_add,map_smul,map_sub,LinearEquiv.coe_toLinearMap,h]
  have hg := hc C.S g.prop.2.grade
  have hu : u ∈ C.complexK := by
    refine C.mem_complexK.mpr ⟨?_,hg⟩
    intro v w
    obtain ⟨v,rfl⟩ := (unit.mp hz.1).surjective v
    obtain ⟨w,rfl⟩ := (unit.mp hz.1).surjective w
    rw [he,he,form]
  exact ⟨⟨u,hu,hg,hc x g.prop.2.commute⟩,he⟩

end CayleyArc

end BMSZ.Analysis.SectionTen.Moment.Cycle
