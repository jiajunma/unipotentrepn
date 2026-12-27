import CombUnipotent.Analysis.TensorAssocLift

/-!
# The completed projective associator in Proposition 7.4

Both directions are constructed from the algebraic trilinear rule. We use
density twice to prove that these continuous linear maps are mutually inverse.
-/

noncomputable section
namespace BMSZ.Analysis.CompletedTensor
open UniformSpace Projective
open scoped NNReal

variable {E F J : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  [AddCommGroup J] [Module ℂ J] [TopologicalSpace J]

private def algebraic :
    Projective E F →ₗ[ℂ] J →ₗ[ℂ] Projective E (CompletedTensor F J) :=
  TensorProduct.lift (LinearMap.mk₂ ℂ
    (fun x y ↦ (elementary x).comp (pure y))
    (by intros; apply LinearMap.ext; simp)
    (by intros; apply LinearMap.ext; simp)
    (by intros; apply LinearMap.ext; simp)
    (by intros; apply LinearMap.ext; simp))

omit [TopologicalSpace E] in
private theorem algebraic_pure (x : E) (y : F) (z : J) :
    algebraic (elementary x y) z = elementary x (pureTensor y z) := rfl

theorem exists_shift :
    ∃ L : CompletedTensor (CompletedTensor E F) J →L[ℂ] CompletedTensor E (CompletedTensor F J),
      ∀ (x : E) (y : F) (z : J),
        L (pureTensor (pureTensor x y) z) = pureTensor x (pureTensor y z) := by
  have hb (s : Index (Projective E (CompletedTensor F J))) :
      ∃ (u : Index (Projective E F)) (v : Index J),
        ∀ x y, s.val (algebraic x y) ≤ u.val x * v.val y := by
    obtain ⟨p,w,hp⟩ := product_bound s.property
    obtain ⟨q,v,hq⟩ := completed_product_bound w.property
    refine ⟨⟨gauge p.val q.val,continuous_projective p.property q.property⟩,v,fun t z ↦ ?_⟩
    rw [mul_comm]
    refine (tensorGenerators p.val q.val).bound (s.val.comp (algebraic.flip z))
      (apply_nonneg v.val z) ?_ t
    rintro ⟨x,y⟩
    change s.val (algebraic (elementary x y) z) ≤ v.val z * (p.val x * q.val y)
    rw [algebraic_pure]
    refine (hp x _).trans ((mul_le_mul_of_nonneg_left (hq y z) (apply_nonneg _ _)).trans_eq ?_)
    ring
  obtain ⟨L,hL⟩ := lift_completed_left topology algebraic hb
  exact ⟨L,fun x y z ↦ hL (elementary x y) z⟩

/-- The forward map is the continuous linear extension of reassociation. -/
def shift : CompletedTensor (CompletedTensor E F) J →L[ℂ] CompletedTensor E (CompletedTensor F J) :=
  Classical.choose exists_shift

@[simp] theorem shift_pure (x : E) (y : F) (z : J) :
    shift (pureTensor (pureTensor x y) z) = pureTensor x (pureTensor y z) :=
  Classical.choose_spec exists_shift x y z

/-- Reverse the order of the factors, reassociate, and reverse again. -/
def unshift :
    CompletedTensor E (CompletedTensor F J) →L[ℂ] CompletedTensor (CompletedTensor E F) J :=
  swap.comp ((map (ContinuousLinearMap.id ℂ J) swap).comp
    (shift.comp ((map swap (ContinuousLinearMap.id ℂ E)).comp swap)))

@[simp] theorem unshift_pure (x : E) (y : F) (z : J) :
    unshift (pureTensor x (pureTensor y z)) = pureTensor (pureTensor x y) z := by
  simp [unshift]

/-- Inserting a fixed last vector requires no continuity assumption on its space. -/
def fixedRight [IsTopologicalAddGroup E] (y : F) : E →L[ℂ] CompletedTensor E F := by
  let L : E →ₗ[ℂ] Projective E F := elementary.flip y
  have hc : Continuous L := by
    apply topology.continuous_of_continuous_comp
    rintro ⟨p,q⟩
    let c : ℝ≥0 := ⟨q.val y,apply_nonneg _ _⟩
    refine Seminorm.continuous_of_le (q := c • p.val) (continuous_const.mul p.property) ?_
    exact fun x ↦ (projective_tmul p.val q.val x y).trans_eq (mul_comm _ _)
  exact Completion.toComplL.comp ⟨L,hc⟩

@[simp] theorem fixedRight_apply [IsTopologicalAddGroup E] (x : E) (y : F) :
    fixedRight y x = pureTensor x y := rfl

def fixedLeft [IsTopologicalAddGroup F] (x : E) : F →L[ℂ] CompletedTensor E F :=
  swap.comp (fixedRight x)

@[simp] theorem fixedLeft_apply [IsTopologicalAddGroup F] (x : E) (y : F) :
    fixedLeft x y = pureTensor x y := swap_pure _ _

variable {X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [T2Space X]

theorem ext_left (A B : CompletedTensor (CompletedTensor E F) J →L[ℂ] X)
    (h : ∀ x y z, A (pureTensor (pureTensor x y) z) = B (pureTensor (pureTensor x y) z)) :
    A = B :=
  ext A B fun u z ↦ DFunLike.congr_fun
    (ext (A.comp (fixedRight z)) (B.comp (fixedRight z)) (fun x y ↦ h x y z)) u

theorem ext_right (A B : CompletedTensor E (CompletedTensor F J) →L[ℂ] X)
    (h : ∀ x y z, A (pureTensor x (pureTensor y z)) = B (pureTensor x (pureTensor y z))) :
    A = B := by
  refine ext A B fun x v ↦ ?_
  rw [← fixedLeft_apply x v]
  refine DFunLike.congr_fun (ext (A.comp (fixedLeft x)) (B.comp (fixedLeft x)) ?_) v
  intro y z
  simp only [ContinuousLinearMap.comp_apply,fixedLeft_apply,h]

@[simp] theorem unshift_shift (x : CompletedTensor (CompletedTensor E F) J) :
    unshift (shift x) = x :=
  DFunLike.congr_fun (ext_left (unshift.comp shift) (ContinuousLinearMap.id ℂ _)
    (fun _ _ _ ↦ by simp)) x

@[simp] theorem shift_unshift (x : CompletedTensor E (CompletedTensor F J)) :
    shift (unshift x) = x :=
  DFunLike.congr_fun (ext_right (shift.comp unshift) (ContinuousLinearMap.id ℂ _)
    (fun _ _ _ ↦ by simp)) x

/-- Associativity of the completed complex projective tensor product. -/
def assoc :
    CompletedTensor (CompletedTensor E F) J ≃L[ℂ] CompletedTensor E (CompletedTensor F J) where
  toLinearMap := shift.toLinearMap
  invFun := unshift
  left_inv := unshift_shift
  right_inv := shift_unshift
  continuous_toFun := shift.continuous
  continuous_invFun := unshift.continuous

@[simp] theorem assoc_pure (x : E) (y : F) (z : J) :
    assoc (pureTensor (pureTensor x y) z) = pureTensor x (pureTensor y z) := shift_pure x y z

@[simp] theorem assoc_symm_pure (x : E) (y : F) (z : J) :
    assoc.symm (pureTensor x (pureTensor y z)) = pureTensor (pureTensor x y) z :=
  unshift_pure x y z

variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]

/-- Reassociation intertwines all three continuous operators, in particular
the three fixed group elements used in the double theta lift. -/
theorem assoc_map (A : E →L[ℂ] U) (B : F →L[ℂ] V) (C : J →L[ℂ] W)
    (x : CompletedTensor (CompletedTensor E F) J) :
    assoc (map (map A B) C x) = map A (map B C) (assoc x) := by
  have he := ext_left (shift.comp (map (map A B) C)) ((map A (map B C)).comp shift)
    (fun _ _ _ ↦ by simp)
  exact DFunLike.congr_fun he x

theorem assoc_symm_map (A : E →L[ℂ] U) (B : F →L[ℂ] V) (C : J →L[ℂ] W)
    (x : CompletedTensor E (CompletedTensor F J)) :
    assoc.symm (map A (map B C) x) = map (map A B) C (assoc.symm x) := by
  have he := ext_right (unshift.comp (map A (map B C))) ((map (map A B) C).comp unshift)
    (fun _ _ _ ↦ by simp)
  exact DFunLike.congr_fun he x

end BMSZ.Analysis.CompletedTensor
