import CombUnipotent.Theory.OrthogonalCartanSigns

/-! # Compact representatives and the compensating sign on the extra axis -/

noncomputable section

namespace BMSZ.Theory.OrthogonalCartan
open Counting Counting.BlockSigns
open SplitVogan (Torus Character pull)
open GenuineCartan (Plane scale)
open ClassicalSpace (Coord orthogonal)
open FineMatrix.RealO (split split_pad pad split_dot split_star)
open scoped Classical ComplexConjugate

open SignedPerm (parity parity_sq)
variable {n r : ℕ} (g : SignedPerm (Fin n))

/-- The parity character on the extra coordinates. -/
def tail (r : ℕ) : SignedPerm (Fin r) :=
  ⟨1,fun _ ↦ parity g,fun _ ↦ parity_sq _⟩

def negativePart (r : ℕ) : Coord (n+r) ≃ₗ[ℂ] Coord (n+r) :=
  (split n r).trans ((((permute g.π).trans (signs g)).prodCongr (signs (tail g r))).trans
    (split n r).symm)

theorem split_negative (x : Coord (n+r)) :
    split n r (negativePart g r x) =
      (signs g (permute g.π (split n r x).1),signs (tail g r) (split n r x).2) :=
  (split n r).apply_symm_apply _

theorem negative_dot (x y : Coord (n+r)) :
    negativePart g r x ⬝ᵥ negativePart g r y = x ⬝ᵥ y := by
  rw [split_dot r,split_dot r x,split_negative,split_negative,signs_dot,signs_dot,permute_dot]

theorem negative_star (x : Coord (n+r)) :
    star (negativePart g r x) = negativePart g r (star x) := by
  apply (split n r).injective
  rw [split_star,split_negative,split_negative,split_star]
  exact Prod.ext (signs_star _ _) (signs_star _ _)

def compact (r : ℕ) : (orthogonal n (n+r)).compactGroup := by
  refine ⟨(permute g.π).prodCongr (negativePart g r),⟨?_,?_⟩,?_⟩
  · intro x y
    change permute g.π x.1 ⬝ᵥ permute g.π y.1 - negativePart g r x.2 ⬝ᵥ negativePart g r y.2 =
      x.1 ⬝ᵥ y.1 - x.2 ⬝ᵥ y.2
    rw [permute_dot,negative_dot]
  · exact fun x ↦ Prod.ext rfl (negative_star g x.2)
  exact fun x ↦ Prod.ext rfl (map_neg (negativePart g r) x.2).symm

theorem negative_det (r : ℕ) :
    LinearMap.det (negativePart g r).toLinearMap =
      parity g * LinearMap.det (permute g.π).toLinearMap * parity g ^ r := by
  let M := ((permute g.π).trans (signs g)).toLinearMap.prodMap (signs (tail g r)).toLinearMap
  calc
    _ = LinearMap.det M := LinearMap.det_conj M (split n r).symm
    _ = _ := by
      unfold M
      rw [LinearMap.det_prodMap,signs_det]
      change LinearMap.det ((signs g).toLinearMap * (permute g.π).toLinearMap) * _ = _
      rw [map_mul,signs_det]
      simp [tail,SignedPerm.parity_apply]

theorem compact_det (r : ℕ) :
    LinearMap.det (compact g r).val.toLinearMap = parity g * parity g ^ r := by
  change LinearMap.det ((permute g.π).toLinearMap.prodMap (negativePart g r).toLinearMap) = _
  rw [LinearMap.det_prodMap,negative_det,← mul_assoc,mul_left_comm,permute_det,mul_one]

theorem determinant_one (hr : r = 0 ∨ r = 1) :
    LinearMap.det (compact g r).val.toLinearMap = 1 ↔ r = 1 ∨ g ∈ SignedPerm.even _ := by
  rw [compact_det,SignedPerm.mem_even]
  rcases hr with rfl|rfl <;> simp

end BMSZ.Theory.OrthogonalCartan
