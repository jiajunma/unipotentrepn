import CombUnipotent.Analysis.PrincipalWittFormula

/-!
# Hyperbolic coordinates for a single doubled root

A linear action on a Lorentz space is allowed a compact kernel.
The positive point has coordinates (1,1,0), and its stabilizer is K.
No transitivity theorem, KAK formula, or Bruhat cell is assumed.
-/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Plane
open Real Polar BMSZ.Analysis.Positive
variable {d : ℕ}

abbrev X (d : ℕ) := ℝ × ℝ × Coord d
abbrev Chart (d : ℕ) := ℝ × Coord d
def base : X d := (1,1,0)
def light : X d := (1,0,0)
def norm (v : X d) := v.1 * v.2.1 - sqLen v.2.2
def trace (v : X d) := v.1 + v.2.1

theorem base_norm : norm (base : X d) = 1 := by simp [norm,base,sqLen]
theorem light_norm : norm (light : X d) = 0 := by simp [norm,light,sqLen]
theorem polarization (v : X d) : norm (v + base) = norm v + trace v + 1 := by
  simp [norm,trace,base]
  ring

def point (t : ℝ) (z : Coord d) : X d :=
  (exp (2*t)*(1+sqLen z),exp (-(2*t)),z)

def read (v : X d) : Chart d := (-log v.2.1/2,v.2.2)

theorem read_point (t : ℝ) (z : Coord d) : read (point t z) = (t,z) := by
  simp only [read,point,log_exp]
  ring_nf

theorem point_read (v : X d) (hv : norm v = 1) (hy : 0 < v.2.1) :
    point (read v).1 (read v).2 = v := by
  have ht : 2*(read v).1 = -log v.2.1 := by rw [read]; dsimp; ring
  have hx : v.1*v.2.1 = 1+sqLen v.2.2 := sub_eq_iff_eq_add.mp hv
  rw [point,ht,neg_neg,exp_neg,exp_log hy]
  simp only [read]
  rw [← hx,mul_left_comm,inv_mul_cancel₀ hy.ne',mul_one]

theorem point_injective (p q : Chart d) (h : point p.1 p.2 = point q.1 q.2) : p = q := by
  simpa only [read_point,Prod.mk.eta] using congrArg read h

theorem trace_point (t : ℝ) (z : Coord d) :
    trace (point t z) = 2 + chord (distance t z)^2 := by
  have h : exp t * exp (-t) = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
  have he : sqLen (exp t • z) = exp t ^ 2 * sqLen z := by
    simp only [sqLen,Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum]
  have hn : 0 ≤ chord t ^ 2 + sqLen (exp t • z) :=
    add_nonneg (sq_nonneg _) (sqLen_nonneg _)
  rw [trace,point,distance,chord_radius,stretch,sq_sqrt hn,he,chord]
  simp only [two_mul,neg_add,exp_add]
  nlinarith

variable {G : Type*} [Group G] [TopologicalSpace G] {B K : Subgroup G}

structure Data (B K : Subgroup G) (d : ℕ) where
  act : G →* (X d →ₗ[ℝ] X d)
  preserve : ∀ g v, norm (act g v) = norm v
  forward : ∀ g, 0 < (act g base).2.1
  cont_base : Continuous (fun g ↦ act g base)
  stabilizer : ∀ g, g ∈ K ↔ act g base = base
  param : Chart d → B
  onto : Function.Surjective param
  cont : Continuous param
  matrix : ∀ t z v,
    (act (param (t,z)) v).2 = (exp (-(2*t))*v.2.1,v.2.1 • z + v.2.2)

namespace Data
variable (D : Data B K d)

theorem act_mul (g h : G) (x : X d) : D.act (g*h) x = D.act g (D.act h x) := by
  rw [map_mul,mul_apply_eq_comp]

theorem act_inv (g : G) (x : X d) : D.act g⁻¹ (D.act g x) = x := by
  rw [← D.act_mul,inv_mul_cancel,map_one]
  rfl

theorem compact (k : K) : D.act k base = base := (D.stabilizer k).mp k.property

theorem compact_trace (k : K) (v : X d) : trace (D.act k v) = trace v := by
  have h := D.preserve k (v+base)
  rw [map_add,D.compact,polarization,polarization,D.preserve] at h
  linarith

def coord (g : G) := read (D.act g base)

theorem coord_cont : Continuous D.coord :=
  (((D.cont_base.snd.fst.log (fun x ↦ (D.forward x).ne')).neg).div_const _).prodMk
    D.cont_base.snd.snd

theorem image (t : ℝ) (z : Coord d) : D.act (D.param (t,z)) base = point t z := by
  have he := point_read _ ((D.preserve (D.param (t,z)) base).trans base_norm)
    (D.forward _)
  rw [read,D.matrix] at he
  simpa only [show (base : X d).2.1 = 1 from rfl,show (base : X d).2.2 = 0 from rfl,
    mul_one,one_smul,add_zero,log_exp,neg_neg,show 2*t/2 = t by ring] using he.symm

theorem diagonal (t : ℝ) (v : X d) :
    (D.act (D.param (t,0)) v).1 = exp (2*t)*v.1 := by
  have h (x : X d) (hx : x.2.1 ≠ 0) :
      (D.act (D.param (t,0)) x).1 = exp (2*t)*x.1 := by
    have e := D.preserve (D.param (t,0)) x
    simp only [norm,D.matrix,smul_zero,zero_add,sub_left_inj] at e
    apply mul_right_cancel₀ (mul_ne_zero (exp_pos (-(2*t))).ne' hx)
    rw [e,mul_mul_mul_comm,← exp_add,add_neg_cancel,exp_zero,one_mul]
  by_cases hv : v.2.1 = 0
  · have e := h (v+base) (by simp [hv,base])
    rw [map_add,Prod.fst_add,Prod.fst_add,h base (by simp [base]),mul_add] at e
    exact add_right_cancel e
  · exact h v hv

theorem coord_param (p : Chart d) : D.coord (D.param p) = p := by
  unfold coord
  rw [D.image,read_point]

theorem param_coord (b : B) : D.param (D.coord b) = b := by
  obtain ⟨p,rfl⟩ := D.onto b
  rw [D.coord_param]

def chart : Chart d ≃ₜ B where
  toFun := D.param
  invFun b := D.coord b
  left_inv := D.coord_param
  right_inv := D.param_coord
  continuous_toFun := D.cont
  continuous_invFun := D.coord_cont.comp continuous_subtypeVal

theorem product (t : ℝ) (x : Coord d) (s : ℝ) (y : Coord d) :
    D.param (t,x)*D.param (s,y) = D.param (t+s,exp (-(2*s)) • x + y) := by
  rw [← D.param_coord (D.param (t,x)*D.param (s,y))]
  congr 1
  rw [coord,Subgroup.coe_mul,D.act_mul,D.image,read,D.matrix]
  simp only [point,← exp_add,log_exp]
  ring_nf

end Data
end BMSZ.Analysis.Principal.Model.Plane
