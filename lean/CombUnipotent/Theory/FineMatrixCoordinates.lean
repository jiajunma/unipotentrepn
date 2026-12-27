import CombUnipotent.Theory.FineMatrixDiagonal
import CombUnipotent.Theory.FineMatrixClosed

/-! # The actual orthogonal and symplectic isotropic coordinates -/

noncomputable section

namespace BMSZ.Theory.FineMatrix
open BMSZ.Orbit
open GLUnitary (standard)
open GoodUnitary (Slots)
open ClassicalSpace (Coord)
open Matrix
open scoped Classical ComplexConjugate

open ClassicalSpace (orthogonal symplectic)
open RealO
namespace Frame

/-- Orthogonal signature $(n,n+r)$. In Counting (6.19), $r=1$ for B
and $r=0$ for C and D. The compact quotient reads the first summand. -/
def orthogonalFrame (n r : ℕ) : Frame (orthogonal n (n+r)) n where
  inl := LinearMap.id.prod (pad n r)
  read := LinearMap.fst ℂ _ _
  section_ _ := rfl
  isotropic x y := by
    change x ⬝ᵥ y - pad n r x ⬝ᵥ pad n r y = 0
    rw [pad_dot,sub_self]
  real x := Prod.ext rfl (pad_star r x)
  metric := by
    refine ⟨2,by norm_num,fun x y ↦ ?_⟩
    change x ⬝ᵥ star y - (-pad n r x) ⬝ᵥ star (pad n r y) = 2 * (x ⬝ᵥ star y)
    rw [pad_star,neg_dotProduct,pad_dot,sub_neg_eq_add,two_mul]
  stable u x hx := by
    have h : (orthogonal n (n+r)).L x = -x := by
      change x.1 = 0 at hx
      exact Prod.ext (show x.1 = -x.1 by rw [hx,neg_zero]) rfl
    have he := u.property.2 x
    rw [h,map_neg] at he
    have hh : (u.val x).1 = -(u.val x).1 := congrArg Prod.fst he
    funext i
    change (u.val x).1 i = 0
    have hi : (u.val x).1 i = -(u.val x).1 i := congrFun hh i
    linear_combination hi / 2
  lift M hM := by
    let g := RealO.fromMatrix M hM
    let u := g.op.prodCongr (g.extend r)
    have hu : u ∈ (orthogonal n (n+r)).compactGroup := by
      refine ⟨⟨?_,?_⟩,?_⟩
      · intro x y
        change g.op x.1 ⬝ᵥ g.op y.1 - g.extend r x.2 ⬝ᵥ g.extend r y.2 =
          x.1 ⬝ᵥ y.1 - x.2 ⬝ᵥ y.2
        rw [g.dot,g.extend_dot]
      · exact fun x ↦ Prod.ext (g.commute x.1) (g.extend_star r x.2)
      · exact fun x ↦ Prod.ext rfl (map_neg (g.extend r) x.2).symm
    refine ⟨⟨u,hu⟩,?_,fun x ↦ Prod.ext rfl (g.extend_pad r x)⟩
    change LinearMap.det (g.op.toLinearMap.prodMap (g.extend r).toLinearMap) = _
    rw [LinearMap.det_prodMap,g.extend_det,g.det]

open Complex (I)

/-- Symplectic coordinates. The readout $x-i y$ intertwines
$L(x,y)=(y,-x)$ with multiplication by $i$, fixing the sign of the
positive grade before the exterior representation is conjugated. -/
def symplecticFrame (n : ℕ) : Frame (symplectic n) n where
  inl := LinearMap.inl ℂ _ _
  read := LinearMap.fst ℂ _ _ - I • LinearMap.snd ℂ _ _
  section_ x := by
    change x - I • (0 : Coord n) = x
    rw [smul_zero,sub_zero]
  isotropic x y := by
    change x ⬝ᵥ (0 : Coord n) - (0 : Coord n) ⬝ᵥ y = 0
    simp
  real x := Prod.ext rfl (star_zero _)
  metric := by
    refine ⟨1,one_ne_zero,fun x y ↦ ?_⟩
    change (0 : Coord n) ⬝ᵥ star (0 : Coord n) - (-x) ⬝ᵥ star y = 1 * (x ⬝ᵥ star y)
    simp [neg_dotProduct]
  stable u x hx := by
    change x.1 - I • x.2 = 0 at hx
    have he := sub_eq_zero.mp hx
    have h : (symplectic n).L x = -I • x := by
      refine Prod.ext ?_ ?_
      · change x.2 = -I • x.1
        rw [he,smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul]
      · change -x.1 = -I • x.2
        rw [he,neg_smul]
    have hh := u.property.2 x
    rw [h,map_smul] at hh
    have ht : -(u.val x).1 = -I • (u.val x).2 := congrArg Prod.snd hh
    rw [neg_smul] at ht
    exact sub_eq_zero.mpr (neg_injective ht)
  lift M hM := by
    let g := RealO.fromMatrix M hM
    let u := g.op.prodCongr g.op
    have hu : u ∈ (symplectic n).compactGroup := by
      refine ⟨⟨?_,?_⟩,?_⟩
      · intro x y
        change g.op x.1 ⬝ᵥ g.op y.2 - g.op x.2 ⬝ᵥ g.op y.1 = x.1 ⬝ᵥ y.2 - x.2 ⬝ᵥ y.1
        rw [g.dot,g.dot]
      · exact fun x ↦ Prod.ext (g.commute x.1) (g.commute x.2)
      · exact fun x ↦ Prod.ext rfl (map_neg g.op x.1).symm
    refine ⟨⟨u,hu⟩,?_,fun _ ↦ Prod.ext rfl (map_zero g.op)⟩
    change LinearMap.det (g.op.toLinearMap.prodMap g.op.toLinearMap) = _
    rw [LinearMap.det_prodMap,g.det]

theorem symplectic_phase {n : ℕ} (x : Coord n × Coord n) :
    (symplecticFrame n).read ((symplectic n).L x) = I • (symplecticFrame n).read x := by
  change x.2 - I • (-x.1) = I • (x.1 - I • x.2)
  rw [smul_neg,sub_neg_eq_add,smul_sub,smul_smul,Complex.I_mul_I,neg_one_smul,
    sub_neg_eq_add,add_comm]

end Frame

end BMSZ.Theory.FineMatrix
