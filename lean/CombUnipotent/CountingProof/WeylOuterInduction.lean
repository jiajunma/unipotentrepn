import CombUnipotent.CountingProof.WeylInduction
import CombUnipotent.Specht.Outer
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-!
# Induction of external tensor products

We construct both maps on generators of the coinvariant presentations.
No irreducibility or finiteness hypotheses on the groups are required.
-/

noncomputable section
namespace BMSZ.Counting.Induction
open Representation Wreath
open scoped TensorProduct

variable {H G K L : Type} [Group H] [Group G] [Group K] [Group L]
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (i : H →* G) (j : K →* L) (σ : Representation ℂ H V) (τ : Representation ℂ K W)

@[simp]
theorem outer_tmul (x : H × K) (v : V) (w : W) :
    outer σ τ x (v ⊗ₜ[ℂ] w) = σ x.1 v ⊗ₜ[ℂ] τ x.2 w :=
  TensorProduct.map_tmul _ _ _ _

private theorem pair_apply (a : H × K) :
    i.prodMap j a = (i a.1,j a.2) := rfl

/-- Take the class in each factor separately. -/
def outward :
    IndV (i.prodMap j) (outer σ τ) →ₗ[ℂ] (IndV i σ ⊗[ℂ] IndV j τ) :=
  descend _ _ (fun x ↦ TensorProduct.map (IndV.mk i σ x.1) (IndV.mk j τ x.2)) (by
    intro a x z
    change ((TensorProduct.map (IndV.mk i σ _) (IndV.mk j τ _)) ∘ₗ outer σ τ a) z = _
    refine LinearMap.congr_fun (TensorProduct.ext' ?_) z
    intro v w
    rw [LinearMap.comp_apply,outer_tmul,TensorProduct.map_tmul,TensorProduct.map_tmul]
    exact congrArg₂ (TensorProduct.tmul ℂ)
      (relation i σ a.1 x.1 v) (relation j τ a.2 x.2 w))

@[simp]
theorem outward_mk (x : G × L) (v : V) (w : W) :
    outward i j σ τ (IndV.mk (i.prodMap j) (outer σ τ) x (v ⊗ₜ[ℂ] w)) =
      IndV.mk i σ x.1 v ⊗ₜ[ℂ] IndV.mk j τ x.2 w := by
  rw [outward,descend_mk,TensorProduct.map_tmul]

/-- First impose the relations for the second group, keeping a representative
of the first class fixed. -/
def liftAt (g : G) :
    IndV j τ →ₗ[ℂ] V →ₗ[ℂ] IndV (i.prodMap j) (outer σ τ) :=
  descend j τ
    (fun l ↦ (TensorProduct.curry (IndV.mk (i.prodMap j) (outer σ τ) (g,l))).flip)
    (by
      intro k l w
      apply LinearMap.ext
      intro v
      have e := relation (i.prodMap j) (outer σ τ) (1,k) (g,l) (v ⊗ₜ[ℂ] w)
      simpa only [LinearMap.flip_apply,TensorProduct.curry_apply,outer_tmul,
        pair_apply,Prod.mk_mul_mk,map_one,one_mul,one_apply_eq_self] using e)

@[simp]
theorem liftAt_mk (g : G) (l : L) (w : W) (v : V) :
    liftAt i j σ τ g (IndV.mk j τ l w) v =
      IndV.mk (i.prodMap j) (outer σ τ) (g,l) (v ⊗ₜ[ℂ] w) := by
  rw [liftAt,descend_mk]
  rfl

/-- Send a tensor of two classes to the class of the corresponding tensor. -/
def inward :
    (IndV i σ ⊗[ℂ] IndV j τ) →ₗ[ℂ] IndV (i.prodMap j) (outer σ τ) :=
  TensorProduct.lift (descend i σ (fun g ↦ (liftAt i j σ τ g).flip) (by
    intro h g v
    apply ext j τ
    intro l w
    have e := relation (i.prodMap j) (outer σ τ) (h,1) (g,l) (v ⊗ₜ[ℂ] w)
    simpa only [LinearMap.flip_apply,liftAt_mk,outer_tmul,pair_apply,
      Prod.mk_mul_mk,map_one,one_mul,one_apply_eq_self] using e))

@[simp]
theorem inward_mk (g : G) (l : L) (v : V) (w : W) :
    inward i j σ τ (IndV.mk i σ g v ⊗ₜ[ℂ] IndV.mk j τ l w) =
      IndV.mk (i.prodMap j) (outer σ τ) (g,l) (v ⊗ₜ[ℂ] w) := by
  rw [inward,TensorProduct.lift.tmul,descend_mk,LinearMap.flip_apply,liftAt_mk]

theorem outward_inward :
    outward i j σ τ ∘ₗ inward i j σ τ = LinearMap.id := by
  apply TensorProduct.ext
  apply ext i σ
  intro g v
  apply ext j τ
  intro l w
  change outward i j σ τ (inward i j σ τ (IndV.mk i σ g v ⊗ₜ[ℂ] IndV.mk j τ l w)) = _
  rw [inward_mk,outward_mk]
  rfl

theorem inward_outward :
    inward i j σ τ ∘ₗ outward i j σ τ = LinearMap.id := by
  apply IndV.hom_ext
  intro x
  apply TensorProduct.ext'
  intro v w
  change inward i j σ τ (outward i j σ τ (IndV.mk _ _ x (v ⊗ₜ[ℂ] w))) = _
  rw [outward_mk,inward_mk]
  rfl

/-- External products commute with ordinary induction for arbitrary group maps. -/
def outerInd :
    (ind (i.prodMap j) (outer σ τ)).Equiv (outer (ind i σ) (ind j τ)) := by
  let e : IndV (i.prodMap j) (outer σ τ) ≃ₗ[ℂ] IndV i σ ⊗[ℂ] IndV j τ :=
    { outward i j σ τ with
      invFun := inward i j σ τ
      left_inv := fun z ↦ LinearMap.congr_fun (inward_outward i j σ τ) z
      right_inv := fun z ↦ LinearMap.congr_fun (outward_inward i j σ τ) z }
  refine Representation.Equiv.mk e (fun x ↦ ?_)
  apply IndV.hom_ext
  intro y
  apply TensorProduct.ext'
  intro v w
  change outward i j σ τ (ind (i.prodMap j) (outer σ τ) x
    (IndV.mk _ _ y (v ⊗ₜ[ℂ] w))) =
    outer (ind i σ) (ind j τ) x (outward i j σ τ (IndV.mk _ _ y (v ⊗ₜ[ℂ] w)))
  rw [ind_mk,outward_mk,outward_mk,outer_tmul,ind_mk,ind_mk]
  rfl

@[simp]
theorem outerInd_mk (x : G × L) (v : V) (w : W) :
    outerInd i j σ τ (IndV.mk (i.prodMap j) (outer σ τ) x (v ⊗ₜ[ℂ] w)) =
      IndV.mk i σ x.1 v ⊗ₜ[ℂ] IndV.mk j τ x.2 w :=
  outward_mk i j σ τ x v w

variable {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z]

/-- Transport a pair of intertwining equivalences to their external product. -/
def outerCongr {α : Representation ℂ H V} {β : Representation ℂ K W}
    {γ : Representation ℂ H X} {δ : Representation ℂ K Y}
    (a : α.Equiv γ) (b : β.Equiv δ) : (outer α β).Equiv (outer γ δ) :=
  Representation.Equiv.mk (TensorProduct.congr a.toLinearEquiv b.toLinearEquiv) (by
    intro x
    apply TensorProduct.ext'
    intro v w
    rw [LinearMap.comp_apply,LinearMap.comp_apply,outer_tmul]
    change a.toIntertwiningMap (α x.1 v) ⊗ₜ[ℂ] b.toIntertwiningMap (β x.2 w) =
      outer γ δ x (a.toIntertwiningMap v ⊗ₜ[ℂ] b.toIntertwiningMap w)
    rw [outer_tmul,a.toIntertwiningMap.isIntertwining,b.toIntertwiningMap.isIntertwining])

theorem outerCongr_tmul {γ : Representation ℂ H X} {δ : Representation ℂ K Y}
    (a : σ.Equiv γ) (b : τ.Equiv δ) (v : V) (w : W) :
    outerCongr a b (v ⊗ₜ[ℂ] w) = a v ⊗ₜ[ℂ] b w := rfl

/-- Distribute an outer tensor over the direct sum of two good factors. -/
def outerProd (υ : Representation ℂ K Y) :
    (outer σ (τ.prod υ)).Equiv ((outer σ τ).prod (outer σ υ)) :=
  Representation.Equiv.mk (TensorProduct.prodRight ℂ ℂ V W Y) (by
    intro x
    apply TensorProduct.ext'
    intro v w
    rw [LinearMap.comp_apply,LinearMap.comp_apply,outer_tmul]
    change (σ x.1 v ⊗ₜ[ℂ] τ x.2 w.1,σ x.1 v ⊗ₜ[ℂ] υ x.2 w.2) =
      (outer σ τ x (v ⊗ₜ[ℂ] w.1),outer σ υ x (v ⊗ₜ[ℂ] w.2))
    rw [outer_tmul,outer_tmul])

theorem outerProd_tmul (υ : Representation ℂ K Y) (v : V) (w : W) (y : Y) :
    outerProd σ τ υ (v ⊗ₜ[ℂ] (w,y)) = (v ⊗ₜ[ℂ] w,v ⊗ₜ[ℂ] y) := rfl

variable {α : Representation ℂ G X} {β : Representation ℂ L Y} {γ : Representation ℂ L Z}

theorem indOuter (a : (ind i σ).Equiv α) (b : (ind j τ).Equiv β) :
    Nonempty ((ind (i.prodMap j) (outer σ τ)).Equiv (outer α β)) :=
  ⟨(outerInd i j σ τ).trans (outerCongr a b)⟩

theorem indOuterProd (a : (ind i σ).Equiv α) (b : (ind j τ).Equiv (β.prod γ)) :
    Nonempty ((ind (i.prodMap j) (outer σ τ)).Equiv ((outer α β).prod (outer α γ))) :=
  ⟨((outerInd i j σ τ).trans (outerCongr a b)).trans (outerProd α β γ)⟩

end BMSZ.Counting.Induction
