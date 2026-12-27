import CombUnipotent.Analysis.QuaternionFourANFrame

/-! # The positive triangular subgroup on the isotropic flag -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.QFour.AN
open Real Witt

def V : Space := (0,sndVec)

theorem J_U : J U = -V := by simp [J,J₂,U,V,fstVec,sndVec]
theorem J_V : J V = U := by simp [J,J₂,U,V,fstVec,sndVec]
theorem orth : spaceForm.h E U = 0 := (form_E U).trans (map_zero _)
theorem null_U : spaceForm.h U (datum.J U) = 0 := (form_U (J U)).trans (map_zero _)

theorem basis_ext {g h : G} (he : act g E = act h E) (hu : act g U = act h U)
    (hf : act g F = act h F) (hv : act g V = act h V) : g = h := by
  apply act_ext
  rintro ⟨x,y⟩
  have e : (x,y) = (right (QMat.pack x.1) E + right (QMat.pack x.2) F) +
      (right (QMat.pack y.1) U + right (QMat.pack y.2) V) := by
    rw [first_expand, U,V,second_expand,Prod.mk_add_mk,add_zero,zero_add]
  simp only [e,map_add,act_right,he,hu,hf,hv]

structure Shape (g : G) (r s : ℝ) (q : Quat) : Prop where
  pos₁ : 0 < r
  pos₂ : 0 < s
  line : g E = r • E
  plane : g U = datum.R q E + s • U

variable {g h : G} {r s x y : ℝ} {q z : Quat}

theorem Shape.one : Shape 1 1 1 0 :=
  ⟨zero_lt_one,zero_lt_one,by rw [datum.one_apply,one_smul],
    by rw [datum.one_apply,one_smul,spaceForm.R_zero,zero_add]⟩

theorem Shape.mul (a : Shape g r s q) (b : Shape h x y z) :
    Shape (g*h) (r*x) (s*y) (r • z + y • q) := by
  refine ⟨mul_pos a.pos₁ b.pos₁,mul_pos a.pos₂ b.pos₂,?_,?_⟩
  · rw [datum.mul_apply,b.line,datum.smul_apply,a.line,smul_smul,mul_comm]
  · rw [datum.mul_apply,b.plane,datum.add_apply,datum.smul_apply,datum.comm,a.line,a.plane,
      map_smul,smul_add,spaceForm.R_add,spaceForm.R_scale,spaceForm.R_scale,smul_smul,
      mul_comm s,add_assoc]

theorem Shape.inv (a : Shape g r s q) :
    Shape g⁻¹ r⁻¹ s⁻¹ (-(s⁻¹ * r⁻¹) • q) := by
  have he : g⁻¹ E = r⁻¹ • E := by
    apply datum.injective g
    rw [datum.apply_inv,datum.smul_apply,a.line,smul_smul,inv_mul_cancel₀ a.pos₁.ne',one_smul]
  refine ⟨inv_pos.mpr a.pos₁,inv_pos.mpr a.pos₂,he,?_⟩
  apply datum.injective g
  rw [datum.apply_inv,datum.add_apply,datum.comm,datum.smul_apply,a.line,a.plane,
    spaceForm.R_scale,map_smul,smul_add,smul_smul,smul_smul,
    inv_mul_cancel₀ a.pos₂.ne',one_smul,neg_mul,mul_assoc,inv_mul_cancel₀ a.pos₁.ne',
    mul_one,neg_smul,neg_add_cancel_left]

def B : Subgroup G where
  carrier := {g | ∃ r s q, Shape g r s q}
  one_mem' := ⟨_,_,_,Shape.one⟩
  mul_mem' := by
    rintro g h ⟨_,_,_,a⟩ ⟨_,_,_,b⟩
    exact ⟨_,_,_,a.mul b⟩
  inv_mem' := by
    rintro g ⟨_,_,_,a⟩
    exact ⟨_,_,_,a.inv⟩

theorem reduce (g : G) : ∃ k : K, k.val * g ∈ B := by
  have he : spaceForm.h U E = 0 := by rw [spaceForm.flip E,orth,QMat.adj_zero]
  have he' : spaceForm.h U (datum.J E) = 0 := (form_U (J E)).trans (map_zero _)
  obtain ⟨k,r,s,q,hr,hs,he,hu⟩ :=
    spaceForm.reduce_pair dot_E dot_U null_E null_U he he' g
  exact ⟨k,r,s,q,hr,hs,he,hu⟩

theorem Shape.firstSq_eq (a : Shape g r s q) : firstSq g = r^2 := by
  change datum.dot (g E) (g E) = _
  rw [a.line,datum.dot_smul,dot_E,mul_one]

theorem Shape.areaSq_eq (a : Shape g r s q) : areaSq g = (r*s)^2 := by
  have he : spaceForm.h (r • E) (s • U) = 0 := by
    rw [spaceForm.scale_left,spaceForm.smul,orth,smul_zero,smul_zero]
  have h : datum.R (r⁻¹ • q) (r • E) = datum.R q E := by
    rw [spaceForm.R_scale,map_smul,smul_smul,inv_mul_cancel₀ a.pos₁.ne',one_smul]
  change spaceForm.area (g E) (g U) = _
  rw [a.line,a.plane,add_comm,← h,spaceForm.area_shear,spaceForm.area_orth he,
    datum.dot_smul,datum.dot_smul,dot_E,dot_U,mul_one,mul_one,mul_pow]

def first (g : G) := √(firstSq g)
def second (g : G) := √(areaSq g) / first g
def extra (g : G) := spaceForm.h E (g U)

theorem Shape.read (a : Shape g r s q) :
    first g = r ∧ second g = s ∧ extra g = q := by
  have h : first g = r := by rw [first,a.firstSq_eq,sqrt_sq a.pos₁.le]
  refine ⟨h,?_,?_⟩
  · rw [second,a.areaSq_eq,sqrt_sq (mul_pos a.pos₁ a.pos₂).le,h,
      mul_div_cancel_left₀ _ a.pos₁.ne']
  · rw [extra,a.plane,spaceForm.add,spaceForm.right,spaceForm.self,dot_E,QMat.center_eq,
      one_smul,QMat.e_mul,spaceForm.smul,orth,smul_zero,add_zero]

theorem Shape.unique (a : Shape g r s q) (b : Shape g x y z) :
    r = x ∧ s = y ∧ q = z :=
  ⟨a.read.1.symm.trans b.read.1,a.read.2.1.symm.trans b.read.2.1,
    a.read.2.2.symm.trans b.read.2.2⟩

theorem shape (b : B) : Shape b.val (first b.val) (second b.val) (extra b.val) := by
  obtain ⟨r,s,q,h⟩ := b.property
  rw [h.read.1,h.read.2.1,h.read.2.2]
  exact h

end BMSZ.Analysis.Principal.Model.QFour.AN
