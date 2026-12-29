import CombUnipotent.Analysis.HeisenbergExtension
import CombUnipotent.Analysis.HeisenbergGrowth
import CombUnipotent.Analysis.OpenCellCompactOneParamAll

/-!
# The topology and conjugation action of a Heisenberg semidirect product

Use the ordinary product topology in exponential coordinates. Conjugation
on the normal group is a continuous finite dimensional matrix representation.
The central shear from the Heisenberg factor is retained.
-/

noncomputable section
namespace BMSZ.Analysis.Heisenberg.Jacobi
open SemidirectProduct

variable {l : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
  {α : G →* MulAut (Point l)}

@[instance_reducible] def topology (α : G →* MulAut (Point l)) : TopologicalSpace (Point l ⋊[α] G) :=
  TopologicalSpace.induced (fun a ↦ ((coordinates l).symm a.left,a.right)) inferInstance

attribute [local instance] topology

theorem coordinates_continuous :
    Continuous fun a : Point l ⋊[α] G ↦ ((coordinates l).symm a.left,a.right) :=
  continuous_induced_dom

/-- A continuous linear realization of the given automorphisms. The
multiplication law follows from their action on group coordinates. -/
structure LinearAction (α : G →* MulAut (Point l)) where
  act : G → Parameters l →L[ℝ] Parameters l
  cont : Continuous act
  apply : ∀ g x, α g (coordinates l x) = coordinates l (act g x)

namespace LinearAction
variable (A : LinearAction α)

theorem uncoordinate (g : G) (a : Point l) :
    (coordinates l).symm (α g a) = A.act g ((coordinates l).symm a) := by
  apply (coordinates l).injective
  rw [Equiv.apply_symm_apply,← A.apply,Equiv.apply_symm_apply]

def product (x y : Parameters l) : Parameters l :=
  (x.1 + y.1,x.2.1 + y.2.1,x.2.2 + y.2.2 + (dot y.2.1 x.1 - dot x.2.1 y.1))

theorem product_continuous :
    Continuous (fun p : Parameters l × Parameters l ↦ product p.1 p.2) := by
  unfold product dot
  fun_prop

include A in
theorem group [IsTopologicalGroup G] : IsTopologicalGroup (Point l ⋊[α] G) where
  continuous_mul := by
    refine continuous_induced_rng.mpr ?_
    have hc := coordinates_continuous (α := α)
    have hx := hc.comp (continuous_fst (Y := Point l ⋊[α] G))
    have hy := hc.comp (continuous_snd (X := Point l ⋊[α] G))
    change Continuous (fun p : (Point l ⋊[α] G) × (Point l ⋊[α] G) ↦
      (product ((coordinates l).symm p.1.left)
        ((coordinates l).symm (α p.1.right p.2.left)),p.1.right * p.2.right))
    simp_rw [A.uncoordinate]
    exact (product_continuous.comp
      (hx.fst.prodMk ((A.cont.comp hx.snd).clm_apply hy.fst))).prodMk (hx.snd.mul hy.snd)
  continuous_inv := by
    refine continuous_induced_rng.mpr ?_
    have hc := coordinates_continuous (α := α)
    change Continuous (fun a : Point l ⋊[α] G ↦
      ((coordinates l).symm (α a.right⁻¹ a.left⁻¹),a.right⁻¹))
    simp_rw [A.uncoordinate]
    exact ((A.cont.comp hc.snd.inv).clm_apply hc.fst.neg).prodMk hc.snd.inv

def shear (a : Point l) : Parameters l →L[ℝ] Parameters l :=
  LinearMap.toContinuousLinearMap {
    toFun x := (x.1,x.2.1,x.2.2 + 2 * (dot x.2.1 a.q - dot a.p x.1))
    map_add' x y := by
      simp only [Prod.fst_add,Prod.snd_add,add_dot,dot_add,Prod.mk_add_mk]
      congr 2
      ring
    map_smul' r x := by
      simp only [Prod.smul_fst,Prod.smul_snd,smul_dot,dot_smul,RingHom.id_apply,Prod.smul_mk,
        smul_eq_mul]
      congr 2
      ring }

theorem shear_apply (a : Point l) (x : Parameters l) :
    a * coordinates l x * a⁻¹ = coordinates l (shear a x) := by
  change a * Point.mk x.1 x.2.1 x.2.2 * Point.mk (-a.q) (-a.p) (-a.z) =
    Point.mk x.1 x.2.1 (x.2.2 + 2 * (dot x.2.1 a.q - dot a.p x.1))
  simp only [Point.mul_def,add_dot,dot_add,← neg_one_smul ℝ a.q,← neg_one_smul ℝ a.p,
    dot_smul,smul_dot]
  congr 1 <;> simp
  ring

def transform (a : Point l ⋊[α] G) : Parameters l →L[ℝ] Parameters l :=
  (shear a.left).comp (A.act a.right)

theorem conjugation (a : Point l ⋊[α] G) (x : Parameters l) :
    inl (coordinates l (A.transform a x)) = a * inl (coordinates l x) * a⁻¹ := by
  unfold transform
  rw [ContinuousLinearMap.comp_apply,← shear_apply,← A.apply,map_mul,map_mul,
    map_inv,inl_aut,map_inv]
  conv_rhs => rw [← inl_left_mul_inr_right a,mul_inv_rev]
  simp only [mul_assoc]

def matrix : (Point l ⋊[α] G) →* (Parameters l →L[ℝ] Parameters l) where
  toFun := A.transform
  map_one' := by
    apply ContinuousLinearMap.ext
    intro x
    change A.transform 1 x = x
    apply (coordinates l).injective
    apply inl_injective (φ := α)
    rw [A.conjugation,one_mul,inv_one,mul_one]
  map_mul' a b := by
    apply ContinuousLinearMap.ext
    intro x
    change A.transform (a*b) x = A.transform a (A.transform b x)
    apply (coordinates l).injective
    apply inl_injective (φ := α)
    rw [A.conjugation,A.conjugation,A.conjugation,mul_inv_rev]
    simp only [mul_assoc]

theorem matrix_continuous : Continuous A.matrix := by
  apply continuous_clm_apply.mpr
  intro x
  let u (a : Point l ⋊[α] G) := A.act a.right x
  let v (a : Point l ⋊[α] G) := (coordinates l).symm a.left
  have hc := coordinates_continuous (α := α)
  have hu : Continuous u := (A.cont.comp hc.snd).clm_apply continuous_const
  have hv : Continuous v := hc.fst
  change Continuous fun a ↦ ((u a).1,(u a).2.1,
    (u a).2.2 + 2 * (dot (u a).2.1 (v a).1 - dot (v a).2.1 (u a).1))
  unfold dot
  fun_prop

end LinearAction
end BMSZ.Analysis.Heisenberg.Jacobi
