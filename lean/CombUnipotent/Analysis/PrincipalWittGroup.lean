import CombUnipotent.Analysis.PrincipalWittAction

/-!
# The two quaternionic matrix groups
-/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.QMat
open Real Witt Plane Polar

inductive Form
  | orthogonal
  | symplectic

namespace Form
def dim : Form → ℕ
  | .orthogonal => 1
  | .symplectic => 3

def axis : (s : Form) → Axis s.dim
  | .orthogonal => realAxis
  | .symplectic => imagAxis

theorem sign_sq (s : Form) : s.axis.sign * s.axis.sign = 1 := by
  cases s <;> norm_num [axis,realAxis,imagAxis]

theorem square (s : Form) : prod s.axis.J s.axis.J = s.axis.sign • unit := by
  rw [s.axis.off]
  simp [Axis.J,unit]

def reverse (s : Form) (A : Mat) := s.axis.sign • prod (prod s.axis.J (starM A)) s.axis.J

end Form

theorem star_unit : starM unit = unit := by simp [starM,unit,adj_e,adj_zero]

variable {d : ℕ} {P : Axis d}

theorem Preserves.one (P : Axis d) : Preserves P unit := by
  constructor <;> rw [star_unit,unit_prod,prod_unit]

theorem Preserves.multiply {A B : Mat} (ha : Preserves P A) (hb : Preserves P B) :
    Preserves P (prod A B) := by
  constructor
  · have h := hb.right
    rw [prod_assoc] at h
    simp only [star_prod,prod_assoc]
    rw [← prod_assoc P.J (starM B),← prod_assoc B,h,← prod_assoc,ha.right]
  · have h := ha.left
    rw [prod_assoc] at h
    simp only [star_prod,prod_assoc]
    rw [← prod_assoc P.J A,← prod_assoc (starM A),h,← prod_assoc,hb.left]

variable {s : Form} {A : Mat}

theorem Preserves.rev_mul (h : Preserves s.axis A) : prod (s.reverse A) A = unit := by
  have e := h.left
  rw [prod_assoc] at e
  rw [Form.reverse,prod_smul_left,prod_assoc,prod_assoc,e,s.square,
    smul_smul,s.sign_sq,one_smul]

theorem Preserves.mul_rev (h : Preserves s.axis A) : prod A (s.reverse A) = unit := by
  rw [Form.reverse,prod_smul_right,← prod_assoc,← prod_assoc,h.right,s.square,
    smul_smul,s.sign_sq,one_smul]

theorem Preserves.inverse (h : Preserves s.axis A) : Preserves s.axis (s.reverse A) := by
  have h₁ : prod (starM A) (starM (s.reverse A)) = unit := by
    rw [← star_prod,h.rev_mul,star_unit]
  have h₂ : prod (starM (s.reverse A)) (starM A) = unit := by
    rw [← star_prod,h.mul_rev,star_unit]
  constructor
  · calc
      _ = prod (prod (s.reverse A) (prod (prod A s.axis.J) (starM A))) (starM (s.reverse A)) :=
        by rw [h.right]
      _ = _ := by rw [← prod_assoc,← prod_assoc,h.rev_mul,unit_prod,prod_assoc,h₁,prod_unit]
  · calc
      _ = prod (prod (starM (s.reverse A)) (prod (prod (starM A) s.axis.J) A)) (s.reverse A) :=
        by rw [h.left]
      _ = _ := by rw [← prod_assoc,← prod_assoc,h₂,unit_prod,prod_assoc,h.mul_rev,prod_unit]

theorem cont_prod : Continuous (fun p : Mat × Mat ↦ prod p.1 p.2) := by
  unfold prod mul
  fun_prop

theorem cont_star : Continuous starM := by unfold starM adj; fun_prop

theorem product_cont {T : Type*} [TopologicalSpace T] {f g : T → Mat}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x ↦ prod (f x) (g x)) :=
  by unfold prod mul; fun_prop

theorem cont_reverse (s : Form) : Continuous s.reverse :=
  (continuous_const (y := s.axis.sign)).smul
    (product_cont (product_cont (continuous_const (y := s.axis.J)) cont_star)
      (continuous_const (y := s.axis.J)))

abbrev Iso (s : Form) := {A : Mat // Preserves s.axis A}

instance (s : Form) : Group (Iso s) where
  one := ⟨unit,Preserves.one _⟩
  mul A B := ⟨prod A B,A.property.multiply B.property⟩
  inv A := ⟨s.reverse A,A.property.inverse⟩
  one_mul A := Subtype.ext (unit_prod A)
  mul_one A := Subtype.ext (prod_unit A)
  mul_assoc A B C := Subtype.ext (prod_assoc A B C)
  inv_mul_cancel A := Subtype.ext A.property.rev_mul

instance (s : Form) : IsTopologicalGroup (Iso s) where
  continuous_mul := (cont_prod.comp ((continuous_subtypeVal.comp continuous_fst).prodMk
    (continuous_subtypeVal.comp continuous_snd))).subtype_mk _
  continuous_inv := ((cont_reverse s).comp continuous_subtypeVal).subtype_mk _

theorem closed_iso (s : Form) : IsClosed {A : Mat | Preserves s.axis A} := by
  have he : {A : Mat | Preserves s.axis A} =
      {A | prod (prod A s.axis.J) (starM A) = s.axis.J} ∩
      {A | prod (prod (starM A) s.axis.J) A = s.axis.J} := by
    ext A
    exact ⟨fun h ↦ ⟨h.right,h.left⟩,fun h ↦ ⟨h.1,h.2⟩⟩
  rw [he]
  apply IsClosed.inter
  · exact isClosed_eq (product_cont (product_cont continuous_id
      (continuous_const (y := s.axis.J))) cont_star) continuous_const
  · exact isClosed_eq (product_cont (product_cont cont_star
      (continuous_const (y := s.axis.J))) continuous_id) continuous_const

instance (s : Form) : LocallyCompactSpace (Iso s) := (closed_iso s).locallyCompactSpace

end BMSZ.Analysis.Principal.Model.QMat
