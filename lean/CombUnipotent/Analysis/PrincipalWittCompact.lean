import CombUnipotent.Analysis.PrincipalWittGroup

/-!
# The compact subgroup in each quaternionic matrix group
-/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.QMat
open Real Witt Plane Polar

variable {s : Form}

theorem compact_inv {A : Iso s} (h : prod A.val (starM A.val) = unit) :
    s.reverse A.val = starM A.val := by
  calc
    _ = prod (s.reverse A.val) (prod A.val (starM A.val)) := by rw [h,prod_unit]
    _ = _ := by rw [← prod_assoc,A.property.rev_mul,unit_prod]

def K (s : Form) : Subgroup (Iso s) where
  carrier := {A | prod A.val (starM A.val) = unit}
  one_mem' := by
    change prod unit (starM unit) = unit
    rw [star_unit,unit_prod]
  mul_mem' := by
    intro A B ha hb
    change prod (prod A.val B.val) (starM (prod A.val B.val)) = unit
    change prod B.val (starM B.val) = unit at hb
    rw [star_prod,prod_assoc,← prod_assoc B.val,hb,unit_prod]
    exact ha
  inv_mem' := by
    intro A ha
    change prod (s.reverse A.val) (starM (s.reverse A.val)) = unit
    rw [compact_inv (A := A) ha,star_star,← compact_inv (A := A) ha,A.property.rev_mul]

theorem quat_le {q : Quat} (h : size q ≤ 1) : ‖q‖ ≤ 1 := by
  rw [Prod.norm_def,max_le_iff]
  unfold size at h
  constructor <;> nlinarith [sq_nonneg ‖q.1‖,sq_nonneg ‖q.2‖]

theorem row_le {a b : Quat} (h : mul a (adj a)+mul b (adj b) = e) : ‖(a,b)‖ ≤ 1 := by
  have he := congrArg (fun q : Quat ↦ q.1.re) h
  rw [mul_adj,mul_adj,← center_add] at he
  change size a+size b = 1 at he
  rw [Prod.norm_def,max_le_iff]
  exact ⟨quat_le (by dsimp; linarith [size_nonneg b]),quat_le (by dsimp; linarith [size_nonneg a])⟩

theorem norm_le {A : Mat} (h : prod A (starM A) = unit) : ‖A‖ ≤ 1 := by
  rw [Prod.norm_def,max_le_iff]
  exact ⟨row_le (congrArg (fun M : Mat ↦ M.1.1) h),row_le (congrArg (fun M : Mat ↦ M.2.2) h)⟩

theorem closed_K (s : Form) : IsClosed (K s : Set (Iso s)) :=
  isClosed_eq (product_cont continuous_subtypeVal (cont_star.comp continuous_subtypeVal))
    continuous_const

instance (s : Form) : CompactSpace (K s) := by
  change CompactSpace ↥(K s : Set (Iso s))
  rw [← isCompact_iff_compactSpace]
  have he := (closed_iso s).isClosedEmbedding_subtypeVal
  apply he.isInducing.isCompact_iff.mpr
  apply (isCompact_closedBall (0 : Mat) 1).of_isClosed_subset (he.isClosedMap _ (closed_K s))
  rintro _ ⟨A,hA,rfl⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  exact norm_le hA

end BMSZ.Analysis.Principal.Model.QMat
