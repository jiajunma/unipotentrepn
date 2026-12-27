import CombUnipotent.Analysis.OpenCellInductionTensor
import Mathlib.MeasureTheory.Group.Integral

/-!
# Equivariant integration on the open cell

After absorbing the stabilizer transformation law in the ambient space,
the induced representation consists of the fixed vectors of the remaining
normalized left action. Translation on the right commutes with averaging.
-/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Induction
open MeasureTheory Frechet

variable {G H Z W : Type*} [Group G] [Group H]
  [AddCommGroup Z] [Module ℂ Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]

def fixed (δ : G →* (W →L[ℂ] W)) : Submodule ℂ W where
  carrier := {w | ∀ g, δ g w = w}
  zero_mem' _ := map_zero _
  add_mem' hx hy g := by rw [map_add,hx,hy]
  smul_mem' c x hx g := by rw [map_smul,hx]

variable {δ : G →* (W →L[ℂ] W)}

theorem fixed_closed [T2Space W] : IsClosed (fixed δ : Set W) := by
  rw [show (fixed δ : Set W) = ⋂ g, {w | δ g w = w} from
    Set.ext fun _ ↦ by rw [Set.mem_iInter]; rfl]
  exact isClosed_iInter fun g ↦ isClosed_eq (δ g).continuous continuous_id

/-- The restriction of right translation to the induced representation. -/
def right (δ : G →* (W →L[ℂ] W)) (R : H →* (W →L[ℂ] W))
    (h : ∀ k g w, δ g (R k w) = R k (δ g w)) :
    H →* (fixed δ →L[ℂ] fixed δ) where
  toFun k := ((R k).comp (fixed δ).subtypeL).codRestrict (fixed δ) (by
    intro w g
    change δ g (R k w.val) = R k w.val
    rw [h,w.prop g])
  map_one' := by
    ext w
    change R 1 w.val = w.val
    rw [map_one]
    rfl
  map_mul' a b := by
    ext w
    change R (a*b) w.val = R a (R b w.val)
    rw [map_mul]
    rfl

variable [MeasurableSpace G] {μ : Measure G} [MeasurableMul G]
  [μ.IsMulLeftInvariant] [SigmaFinite μ] [PolynormableSpace ℂ W] [CompleteSpace W] [T2Space W]
  {ι : Z →L[ℂ] W}
  (c : Control μ (fun g ↦ (δ g).comp ι))

theorem invariant (g : G) (z : Z) : δ g (c.average z) = c.average z := by
  apply ((c.represents z).map (δ g)).unique
  intro L
  refine ⟨(((c.represents z).map (δ g)) L).1,?_⟩
  rw [((c.represents z) L).2]
  have e (k : G) : δ g (((δ k).comp ι) z) = (δ (g * k)).comp ι z := by
    rw [map_mul]
    rfl
  simp only [Function.comp_apply,e]
  exact (integral_mul_left_eq_self (μ := μ) (fun k ↦ L (((δ k).comp ι) z)) g).symm

def xi : Z →L[ℂ] fixed δ :=
  c.average.codRestrict (fixed δ) (fun z g ↦ invariant c g z)

theorem xi_equivariant (L : H →* (Z →L[ℂ] Z)) (R : H →* (W →L[ℂ] W))
    (h : ∀ k g w, δ g (R k w) = R k (δ g w))
    (he : ∀ k z, ι (L k z) = R k (ι z)) (k : H) (z : Z) :
    xi c (L k z) = right δ R h k (xi c z) := by
  apply Subtype.ext
  change c.average (L k z) = R k (c.average z)
  apply (c.represents _).unique
  have ht := (c.represents z).map (R k)
  have heq : (fun g ↦ ((δ g).comp ι) (L k z)) = R k ∘ (fun g ↦ ((δ g).comp ι) z) := by
    funext g
    simp only [ContinuousLinearMap.comp_apply,Function.comp_apply,he,h]
  rw [heq]
  exact ht

end BMSZ.Analysis.OpenCell.Induction
