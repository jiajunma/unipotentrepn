import CombUnipotent.Annihilator.BorelSpan
import CombUnipotent.Annihilator.FlagBasis

/-! # The projection onto the specified Cartan along the root spaces -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D}


namespace Flag.Roots
variable (R : B.Roots)


open LieAlgebra

/-- Use the chosen triangular basis to project a generator to the Cartan. -/
def projectionIn {ι : Type} (b : Basis ι ℂ B.b) : D.L →ₗ[ℂ] B.h :=
  (R.triangularBasis b).constr ℂ (Sum.elim (fun i ↦ B.pr (b i)) fun _ ↦ 0)

theorem projection_borel {ι : Type} (b : Basis ι ℂ B.b) (x : B.b) :
    R.projectionIn b x.val = B.pr x := by
  have he : (R.projectionIn b).comp B.b.incl.toLinearMap = B.pr := by
    apply b.ext
    intro i
    change R.projectionIn b (R.combined b (.inl i)) = B.pr (b i)
    rw [← R.triangular_eq,projectionIn,Basis.constr_basis]
    rfl
  exact DFunLike.congr_fun he x

theorem projection_negative {ι : Type} (b : Basis ι ℂ B.b) (a : R.positive) :
    R.projectionIn b (R.negative a) = 0 := by
  change R.projectionIn b (R.combined b (.inr a)) = 0
  rw [← R.triangular_eq,projectionIn,Basis.constr_basis]
  rfl

def cartanProjection : D.L →ₗ[ℂ] B.h :=
  R.projectionIn (Basis.ofVectorSpace ℂ B.b)

theorem project_borel (x : B.b) : R.cartanProjection x.val = B.pr x :=
  R.projection_borel _ _

theorem project_cartan (H : B.h) : R.cartanProjection H.val = H :=
  (R.project_borel (B.intoBorel H)).trans (B.fixes H)

theorem project_negative (a : R.positive) : R.cartanProjection (R.negative a) = 0 :=
  R.projection_negative _ _

theorem project_bracket (H : B.h) (x : D.L) : R.cartanProjection ⁅H.val,x⁆ = 0 := by
  let g := R.cartanProjection.comp (ad ℂ D.L H.val)
  suffices h : ⊤ ≤ g.ker from h (Submodule.mem_top (x := x))
  rw [← R.triangular_span]
  apply sup_le
  · intro y hy
    change R.cartanProjection (⁅B.intoBorel H,(⟨y,hy⟩ : B.b)⁆ : B.b).val = 0
    rw [R.project_borel,B.bracket]
  apply Submodule.span_le.mpr
  rintro _ ⟨a,rfl⟩
  change R.cartanProjection ⁅H.val,R.negative a⁆ = 0
  rw [(R.negative_root a).2 H,map_smul,R.project_negative,smul_zero]

end Flag.Roots
end BMSZ.Counting.Continuation.AV
