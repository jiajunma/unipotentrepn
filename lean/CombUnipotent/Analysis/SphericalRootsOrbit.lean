import CombUnipotent.Analysis.SphericalRootsAttraction

/-! # Invariance of the open cell and its principal minor -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots
open RootDensity Real MeasureTheory Filter Topology

variable {R : Signature} {n z : ℕ} {o : Order R n}
  {G : Type*} [Group G] [TopologicalSpace G] {B K M L : Subgroup G}
  {C : Triangular.Chart B (w o)}

def cell (B L : Subgroup G) := Set.range (Orbit.coordinate B L.subtype)

omit [TopologicalSpace G] in
theorem cell_iff (B L : Subgroup G) (x : G) :
    x ∈ cell B L ↔ ∃ (b : B) (l : L), (b : G) * (l : G)⁻¹ = x := by
  constructor
  · rintro ⟨⟨l,b⟩,h⟩
    exact ⟨b,l,h⟩
  · rintro ⟨b,l,h⟩
    exact ⟨(l,b),h⟩

namespace Opposite
variable (O : Opposite C K M L)

include O in
theorem compact_mem (m : M) : (m : G)⁻¹ ∈ cell B L := by
  refine (cell_iff _ _ _).mpr ⟨1,O.split (m,0),?_⟩
  rw [Subgroup.coe_one,one_mul,O.read,← element,O.zero,inv_one,mul_one]

include O in
theorem central_preserves (A : Model C K z) (m : M) : Preserves (A.rep m) := by
  have h (s : ℝ) : ray C s * (m : G) * (ray C s)⁻¹ = m := by
    rw [O.central,mul_inv_cancel_right]
  exact A.opposite_limit (x := (m : G)) (k := ⟨m,O.compact m.property⟩) (by simp only [h]; exact tendsto_const_nhds)

include O in
theorem scale (s : ℝ) (x : Coord n) :
    ∃ y, ray C s * O.element x * (ray C s)⁻¹ = O.element y := by
  obtain ⟨v,_,he⟩ := O.reverse
  refine ⟨dilate (w o (s • v)) x,?_⟩
  have h₁ := congrArg Inv.inv (he s)
  rw [mul_inv_rev,mul_inv_rev,inv_inv] at h₁
  have h₂ : (axis C (s • v))⁻¹ * (C.split (0,x) : G) * axis C (s • v) =
      (C.split (0,dilate (w o (s • v)) x) : G) := congrArg Subtype.val (C.conjugate _ _ _)
  simp only [element,opposite]
  rw [← mul_assoc,← mul_assoc,he,mul_assoc _ (O.longest : G)⁻¹,h₁,← h₂]
  simp only [mul_assoc]

include O in
theorem normalize (s : ℝ) (l : L) :
    ∃ j : L, ray C s * (l : G) * (ray C s)⁻¹ = j := by
  obtain ⟨⟨m,x⟩,rfl⟩ := O.split.surjective l
  obtain ⟨y,hy⟩ := O.scale s x
  refine ⟨O.split (m,y),?_⟩
  rw [O.read,O.read,← element,← element,← hy,mul_inv_rev,mul_inv_rev,inv_inv,
    ← mul_assoc,← mul_assoc,O.central]
  simp only [mul_assoc]

variable [IsTopologicalGroup G] [T2Space G]

omit [IsTopologicalGroup G] in
include O in
theorem move {x : G} (h : x ∈ cell B L) (b : B) (s : ℝ) : (b:G) * x * ray C s ∈ cell B L := by
  obtain ⟨c,l,rfl⟩ := (cell_iff _ _ _).mp h
  obtain ⟨j,hj⟩ := O.normalize (-s) l
  have hn : ray C (-s) = (ray C s)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [ray,ray,axis,axis,← Subgroup.coe_mul,← axis_add,neg_smul,neg_add_cancel]
    exact congrArg Subtype.val C.one
  rw [hn,inv_inv] at hj
  refine (cell_iff _ _ _).mpr ⟨b*c*C.axis (s • height R),j,?_⟩
  rw [← hj,Subgroup.coe_mul,Subgroup.coe_mul,← axis,← ray,mul_inv_rev,mul_inv_rev,inv_inv]
  simp only [mul_assoc,mul_inv_cancel_left]

omit [T2Space G] in
include O in
theorem test_nonzero (A : Model C K z) {x : G} (hx : x ∈ cell B L) :
    A.test x ≠ 0 := by
  obtain ⟨b,l,rfl⟩ := (cell_iff _ _ _).mp hx
  obtain ⟨k,hk⟩ := O.limit l⁻¹
  simp only [Subgroup.coe_inv,inv_inv] at hk
  have hm := A.opposite_det hk
  have hd : (principal (A.rep l)).det ≠ 0 := by intro h; simp [h] at hm
  rw [Model.test,mul_inv_rev,inv_inv,← Subgroup.coe_inv,map_mul,← principal_eq,
    Matrix.mul_assoc,(A.positive_block b⁻¹).stable,← Matrix.mul_assoc (A.rep l),← Matrix.mul_assoc,
    principal_eq,Matrix.det_mul,A.positive_det]
  exact mul_ne_zero hd (exp_pos _).ne'

end Opposite
end BMSZ.Analysis.Positive.ClassicalRoots
