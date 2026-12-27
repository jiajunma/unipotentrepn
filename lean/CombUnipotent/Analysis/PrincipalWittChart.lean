import CombUnipotent.Analysis.PrincipalWittPlane

/-!
# The global AN × K chart and the two radial invariances
-/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Plane.Data
open Real Polar BMSZ.Analysis.Positive

variable {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    {B K : Subgroup G} (D : Data B K d)

theorem coord_right (g : G) (k : K) : D.coord (g*k) = D.coord g := by
  rw [coord,D.act_mul,D.compact,coord]

theorem coord_one : D.coord 1 = (0,0) := by
  rw [coord,map_one]
  change read (base : X d) = _
  simp [read,base]

theorem param_zero : D.param (0,0) = 1 := by simpa [D.coord_one] using D.param_coord 1

def a (r : ℝ) : G := D.param (r,0)

theorem a_zero : D.a 0 = 1 := by rw [a,D.param_zero,Subgroup.coe_one]

theorem a_mul (t s : ℝ) : D.a t * D.a s = D.a (t+s) := by
  simp [a,← Subgroup.coe_mul,D.product]

theorem a_inv (t : ℝ) : (D.a t)⁻¹ = D.a (-t) := by
  apply inv_eq_of_mul_eq_one_right
  rw [D.a_mul,add_neg_cancel,D.a_zero]

theorem a_action (r : ℝ) (v : X d) :
    D.act (D.a r) v = (exp (2*r)*v.1,exp (-(2*r))*v.2.1,v.2.2) :=
  Prod.ext (D.diagonal _ _) (by rw [a,D.matrix,smul_zero,zero_add])

def radial (g : G) := distance (D.coord g).1 (D.coord g).2

theorem radial_cont : Continuous D.radial := distance_cont.comp D.coord_cont

theorem radial_nonneg (g : G) : 0 ≤ D.radial g := distance_nonneg _ _

theorem radial_a {r : ℝ} (hr : 0 ≤ r) : D.radial (D.a r) = r := by
  rw [radial,a,D.coord_param]
  exact distance_diag hr

theorem radial_one : D.radial 1 = 0 := by simpa [D.a_zero] using D.radial_a (r := 0) le_rfl

theorem trace_radial (g : G) : trace (D.act g base) = 2 + chord (D.radial g)^2 := by
  have he := point_read _ ((D.preserve g base).trans base_norm) (D.forward g)
  exact (congrArg trace he.symm).trans (trace_point _ _)

theorem radial_left (k : K) (g : G) : D.radial (k*g) = D.radial g := by
  have e := D.compact_trace k (D.act g base)
  rw [← D.act_mul,D.trace_radial,D.trace_radial,add_right_inj] at e
  exact chord_strict.injective ((sq_eq_sq₀ (chord_nonneg.mpr (D.radial_nonneg _))
    (chord_nonneg.mpr (D.radial_nonneg _))).mp e)

theorem radial_right (g : G) (k : K) : D.radial (g*k) = D.radial g := by
  rw [radial,D.coord_right,radial]

def b (g : G) : B := D.param (D.coord g)

theorem b_action (g : G) : D.act (D.b g) base = D.act g base := by
  rw [b,D.image]
  exact point_read _ ((D.preserve g base).trans base_norm) (D.forward g)

def k (g : G) : K :=
  ⟨(↑(D.b g) : G)⁻¹ * g, (D.stabilizer _).mpr (by
    rw [D.act_mul,← D.b_action g,D.act_inv])⟩

theorem b_right (p : B) (q : K) : D.b (p*q) = p := by
  rw [b,D.coord_right,D.param_coord]

variable [IsTopologicalGroup G]

omit [IsTopologicalGroup G] in
theorem b_cont : Continuous D.b := D.cont.comp D.coord_cont

theorem k_cont : Continuous D.k :=
  ((continuous_subtypeVal.comp D.b_cont).inv.mul continuous_id).subtype_mk _

def iwasawa : ANCoordinates B K where
  split := {
    toFun := fun p ↦ (p.2 : G) * (p.1 : G)⁻¹
    invFun := fun g ↦ ((D.k g)⁻¹,D.b g)
    left_inv := by
      rintro ⟨q,p⟩
      change ((D.k (p*(q : G)⁻¹))⁻¹,D.b (p*(q : G)⁻¹)) = _
      rw [← Subgroup.coe_inv,D.b_right]
      congr 1
      apply Subtype.ext
      have h := D.b_right p q⁻¹
      rw [Subgroup.coe_inv] at h
      simp [k,h]
    right_inv := by
      intro g
      change (D.b g : G) * (((D.k g)⁻¹ : K) : G)⁻¹ = _
      rw [Subgroup.coe_inv,inv_inv]
      exact mul_inv_cancel_left _ _
    continuous_toFun := by fun_prop
    continuous_invFun := D.k_cont.inv.prodMk D.b_cont
  }
  mul _ _ := rfl

theorem beta (g : G) : D.iwasawa.β g = D.b g := rfl

theorem height (g : G) : D.coord (D.iwasawa.β g) = D.coord g := D.coord_param _

omit [IsTopologicalGroup G] in
theorem light_action (t : ℝ) (z : Coord d) :
    D.act (D.param (t,z)) light = exp (2*t) • light := by
  have hm : (D.act (D.param (t,z)) light).2 = (0,0) := by simp [D.matrix,light]
  have h := D.preserve (D.param (t,z)) (light+base)
  rw [map_add,D.image] at h
  simp only [norm,Prod.fst_add,Prod.snd_add,hm,zero_add,point] at h
  have ht : exp (2*t) * exp (-(2*t)) = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
  have he : (D.act (D.param (t,z)) light).1 = exp (2*t) := by
    apply mul_right_cancel₀ (exp_pos (-(2*t))).ne'
    have hz : sqLen (0 : Coord d) = 0 := by simp [sqLen]
    rw [ht]
    change (D.act (D.param (t,z)) (1,0,0)).1 * exp (-(2*t)) = _
    simp only [light,base,zero_add,hz] at h
    nlinarith [congrArg (fun s ↦ s*sqLen z) ht]
  exact Prod.ext (by simpa [light] using he) (by simpa [light] using hm)

theorem trace_inverse (g : G) :
    trace (D.act g⁻¹ light) = exp (-(2*(D.coord g).1)) := by
  have h : g⁻¹ = ((D.iwasawa.κ g)⁻¹ : K) * (↑((D.b g)⁻¹) : G) := by
    rw [Subgroup.coe_inv,Subgroup.coe_inv,← mul_inv_rev,← D.beta,D.iwasawa.reconstruct]
  have hb : D.b g = D.param (D.coord g) := rfl
  have he : D.act ((D.b g : B) : G)⁻¹ light = exp (-(2*(D.coord g).1)) • light := by
    have hu := D.act_inv (D.b g) light
    rw [hb,D.light_action,map_smul] at hu
    rw [hb,exp_neg]
    simpa only [inv_smul_smul₀ (exp_pos _).ne'] using
      congrArg ((exp (2*(D.coord g).1))⁻¹ • ·) hu
  rw [h,D.act_mul,D.compact_trace,Subgroup.coe_inv,he]
  simp [trace,light]

end BMSZ.Analysis.Principal.Model.Plane.Data
