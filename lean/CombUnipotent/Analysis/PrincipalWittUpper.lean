import CombUnipotent.Analysis.PrincipalWittCompact

/-!
# The upper triangular subgroup and its global coordinates
-/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.QMat
open Real Witt Plane Polar
variable {d : ℕ} (P : Axis d)

def torus (t : ℝ) : Mat := ((center (exp t),0),(0,center (exp (-t))))
def Axis.unipotent (x : Coord d) : Mat := ((e,P.put x),(0,e))

theorem Axis.torus_iso (t : ℝ) : Preserves P (torus t) := by
  have h : starM (torus t) = torus t := by simp [starM,torus,adj_center,adj_zero]
  have ht : prod (prod (torus t) P.J) (torus t) = P.J := by
    rw [P.off]
    simp only [torus,prod,smul_zero,mul_zero,zero_mul,add_zero,zero_add,mul_smul_left,
      center_mul,J]
    simp only [center_eq,smul_smul,← exp_add,add_neg_cancel,neg_add_cancel,
      exp_zero,one_smul]
  constructor <;> rw [h,ht]

theorem Axis.uni_iso (x : Coord d) : Preserves P (P.unipotent x) := by
  constructor
  · rw [P.off]
    simp [unipotent,starM,prod,adj_e,adj_zero,mul_zero,zero_mul,e_mul,mul_e,
      P.condition,J]
  · rw [P.off]
    simp [unipotent,starM,prod,adj_e,adj_zero,mul_zero,zero_mul,e_mul,mul_e,
      mul_smul_left,P.condition,J]

theorem Axis.upper_iso (t : ℝ) (x : Coord d) : Preserves P (P.upper t x) := by
  have h : P.upper t x = prod (torus t) (P.unipotent x) := by
    simp [prod,torus,unipotent,upper,mul_e,zero_mul,mul_zero,center_mul]
  rw [h]
  exact (P.torus_iso t).multiply (P.uni_iso x)

theorem Axis.upper_one : P.upper 0 0 = unit := by simp [upper,unit,e,center]

theorem Axis.upper_product (t : ℝ) (x : Coord d) (r : ℝ) (y : Coord d) :
    prod (P.upper t x) (P.upper r y) =
      P.upper (t+r) (exp (-(2*r)) • x+y) := by
  have he : exp (t+r) * exp (-(2*r)) = exp (-r) * exp t := by
    rw [← exp_add,← exp_add]; ring_nf
  simp only [prod,upper,mul_zero,zero_mul,add_zero,zero_add,map_add,map_smul,smul_add,
    center_mul,mul_center]
  simp only [center_eq,smul_smul,he,← exp_add,neg_add,smul_zero]
  ring_nf

theorem Axis.upper_cont : Continuous (fun p : Chart d ↦ P.upper p.1 p.2) := by
  have h : Continuous P.put := P.put.continuous_of_finiteDimensional
  unfold upper center
  fun_prop

def triangle (s : Form) (p : Chart s.dim) : Iso s :=
  ⟨s.axis.upper p.1 p.2,s.axis.upper_iso _ _⟩

theorem triangle_mul (s : Form) (t : ℝ) (x : Coord s.dim) (r : ℝ) (y : Coord s.dim) :
    triangle s (t,x) * triangle s (r,y) = triangle s (t+r,exp (-(2*r)) • x+y) :=
  Subtype.ext (s.axis.upper_product t x r y)

def B (s : Form) : Subgroup (Iso s) where
  carrier := Set.range (triangle s)
  one_mem' := ⟨(0,0),Subtype.ext s.axis.upper_one⟩
  mul_mem' := by
    rintro _ _ ⟨⟨t,x⟩,rfl⟩ ⟨⟨r,y⟩,rfl⟩
    exact ⟨_,(triangle_mul s t x r y).symm⟩
  inv_mem' := by
    rintro _ ⟨⟨t,x⟩,rfl⟩
    refine ⟨(-t,-(exp (-(2*(-t))) • x)),(inv_eq_of_mul_eq_one_right ?_).symm⟩
    rw [triangle_mul,add_neg_cancel,add_neg_cancel]
    exact Subtype.ext s.axis.upper_one

def matrices (s : Form) : Matrices (B s) (K s) s.axis where
  mat := Subtype.val
  cont := continuous_subtypeVal
  one := rfl
  mul _ _ := rfl
  iso g := g.property
  compact _ := Iff.rfl
  param p := ⟨triangle s p,p,rfl⟩
  onto := by
    rintro ⟨g,⟨p,rfl⟩⟩
    exact ⟨p,rfl⟩
  cont_param := (s.axis.upper_cont.subtype_mk _).subtype_mk _
  upper _ _ := rfl

instance (s : Form) : LocallyCompactSpace (B s) :=
  (matrices s).plane.chart.symm.isClosedEmbedding.locallyCompactSpace

end BMSZ.Analysis.Principal.Model.QMat
