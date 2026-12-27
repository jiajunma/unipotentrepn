import CombUnipotent.Theory.GenuineCartanReal

/-! # Split orthogonal coordinates for the isotropic frame of Counting (6.19) -/

noncomputable section

namespace BMSZ.Theory.OrthogonalCartan
open Counting Counting.BlockSigns
open SplitVogan (Torus Character pull)
open GenuineCartan (Plane scale)
open ClassicalSpace (Coord orthogonal)
open FineMatrix.RealO (split split_pad pad split_dot split_star)
open scoped Classical ComplexConjugate

variable {n r : ℕ}

abbrev Space (n r : ℕ) := Coord n × Coord (n+r)
abbrev Witt (n r : ℕ) := Plane n × Coord r

/-- Pairs of dual isotropic coordinates together with the remaining
negative space. Here r equals zero or one in the applications. -/
def witt (n r : ℕ) : Witt n r ≃ₗ[ℂ] Space n r where
  toFun v := (v.1.1 + v.1.2,(split n r).symm (v.1.1 - v.1.2,v.2))
  invFun x := (((2 : ℂ)⁻¹ • (x.1 + (split n r x.2).1),
      (2 : ℂ)⁻¹ • (x.1 - (split n r x.2).1)),(split n r x.2).2)
  left_inv v := by
    simp only [LinearEquiv.apply_symm_apply]
    ext i <;> simp <;> ring
  right_inv x := by
    apply Prod.ext
    · ext i
      simp
      ring
    apply (split n r).injective
    simp only [LinearEquiv.apply_symm_apply]
    ext i <;> simp
    ring
  map_add' x y := by
    apply Prod.ext
    · exact add_add_add_comm _ _ _ _
    change (split n r).symm _ = (split n r).symm _ + (split n r).symm _
    rw [← map_add]
    exact congrArg _ (Prod.ext (add_sub_add_comm _ _ _ _) rfl)
  map_smul' c x := by
    apply Prod.ext
    · exact (smul_add c x.1.1 x.1.2).symm
    change (split n r).symm (c • x.1.1 - c • x.1.2,c • x.2) = c • (split n r).symm _
    rw [← smul_sub]
    exact map_smul (split n r).symm c (x.1.1-x.1.2,x.2)

theorem witt_inl (x : Coord n) :
    witt n r ((x,0),0) = (x,pad n r x) := by
  change (x+0,(split n r).symm (x-0,0)) = _
  rw [add_zero,sub_zero]
  rfl

theorem witt_star (v : Witt n r) : witt n r (star v) = star (witt n r v) := by
  apply Prod.ext
  · exact (star_add _ _).symm
  apply (split n r).injective
  simp [witt,split_star]
  exact Prod.ext (star_sub _ _).symm rfl

def pair (x y : Plane n) : ℂ := x.1 ⬝ᵥ y.2 + x.2 ⬝ᵥ y.1

theorem witt_form (v w : Witt n r) :
    (orthogonal n (n+r)).B (witt n r v) (witt n r w) =
      2 * pair v.1 w.1 - v.2 ⬝ᵥ w.2 := by
  change (v.1.1 + v.1.2) ⬝ᵥ (w.1.1 + w.1.2) -
    (split n r).symm (v.1.1-v.1.2,v.2) ⬝ᵥ (split n r).symm (w.1.1-w.1.2,w.2) = _
  rw [split_dot r,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  simp only [pair,add_dotProduct,dotProduct_add,sub_dotProduct,dotProduct_sub]
  ring

end BMSZ.Theory.OrthogonalCartan
