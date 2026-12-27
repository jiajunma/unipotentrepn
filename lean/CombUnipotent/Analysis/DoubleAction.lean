import CombUnipotent.Analysis.DoubleQuotient

/-! # Adjoint operators on the last factor descend through both lifts -/

noncomputable section
namespace BMSZ.Analysis
open MeasureTheory

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  {H G : Type*} [MeasurableSpace H] [MeasurableSpace G] {dh : Measure H} {dg : Measure G}
variable [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace U] [TopologicalSpace V]
variable {J Z : Type*} [AddCommGroup J] [Module ℂ J] [AddCommGroup Z] [Module ℂ Z]
  [TopologicalSpace J] [TopologicalSpace Z]
  {A : G → Pairing E U} {B : H × G → Pairing F V} {C : H → Pairing J Z}
  {a : G → ℝ} {b : H × G → ℝ} {d : H → ℝ}
  {P : Controlled A a} {Q : Controlled B b} {D : Controlled C d}
  {e : H} {i : G} {M : Move B e} {N : Move (B ∘ Prod.swap) i}

/-- A continuous adjoint pair, for instance a group element and its
inverse on the contragredient module. -/
structure Paired (U V : Type*) [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] where
  fst : U →L[ℂ] U
  snd : V →L[ℂ] V

namespace Paired

def preserves (T : Paired J Z) (C : Pairing J Z) :=
  Pairing.Adjoint C T.fst.toLinearMap T.snd.toLinearMap

def last (E U : Type*) [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [AddCommGroup U] [Module ℂ U] [TopologicalSpace U] (T : Paired J Z) :
    Paired (CompletedTensor E J) (CompletedTensor U Z) :=
  ⟨CompletedTensor.map (ContinuousLinearMap.id ℂ E) T.fst,
    CompletedTensor.map (ContinuousLinearMap.id ℂ U) T.snd⟩

variable (T : Paired J Z)

def descend (C : Pairing J Z) (h : T.preserves C) : Paired (J ⧸ C.ker) (Z ⧸ C.flip.ker) :=
  let a : Pairing.Adjoint C T.fst.toLinearMap T.snd.toLinearMap := h
  let b : Pairing.Adjoint C.flip T.snd.toLinearMap T.fst.toLinearMap := fun z j ↦ (a j z).symm
  ⟨⟨a.action,a.continuous_action T.fst.continuous⟩,⟨b.action,b.continuous_action T.snd.continuous⟩⟩

@[simp] theorem descend_fst (C : Pairing J Z) (h : T.preserves C) (x) :
    (T.descend C h).fst (C.ker.mkQ x) = C.ker.mkQ (T.fst x) := rfl

@[simp] theorem descend_snd (C : Pairing J Z) (h : T.preserves C) (x) :
    (T.descend C h).snd (C.flip.ker.mkQ x) = C.flip.ker.mkQ (T.snd x) := rfl

theorem integrated {P : Seminorm ℂ (CompletedTensor F J)}
    {Q : Seminorm ℂ (CompletedTensor V Z)} {K : ℝ} {A : H → Pairing F V}
    (h : ∀ g, T.preserves (C g)) (I : MatrixIntegral dh A C P Q K) :
    (T.last F V).preserves I.form := by
  apply tensor_adjoint _ I.continuous_form _ _ _ _
  intro x y u v
  simp only [I.formula,ContinuousLinearMap.id_apply]
  exact integral_congr_ae (Filter.Eventually.of_forall fun g ↦
    congrArg (fun z ↦ A g x u * z) (h g y v))

end Paired

namespace Iterations
variable (I : Iterations dh dg P Q D M N)
  (T : Paired J Z) (h : ∀ g, T.preserves (C g))

include h in
theorem before_right (g) : (T.last F V).preserves (I.target.form g) :=
  T.integrated h (I.target.step g)

def middle := (T.last F V).descend (I.target.form i) (I.before_right T h i)

theorem after_right (g) :
    (I.middle T h).preserves (I.target.reduced N (Move.const C i) g) := by
  intro x y
  obtain ⟨x,rfl⟩ := (I.target.form i).ker.mkQ_surjective x
  obtain ⟨y,rfl⟩ := (I.target.form i).flip.ker.mkQ_surjective y
  exact I.before_right T h g x y

def actionLeft := (T.last (I.source.Left e) (I.source.Right e)).descend I.left.form
  (T.integrated h I.left)

def actionRight := ((I.middle T h).last E U).descend I.right.form
  ((I.middle T h).integrated (I.after_right T h) I.right)

/-- The two actions really come from the same operator on the triple. -/
theorem actionLeft_mk (x) :
    (I.actionLeft T h).fst (I.left.form.ker.mkQ (I.fromLeft x)) =
    I.left.form.ker.mkQ (I.fromLeft (CompletedTensor.map (ContinuousLinearMap.id ℂ _) T.fst x)) := by
  unfold actionLeft
  rw [Paired.descend_fst]
  congr 1
  exact DFunLike.congr_fun (CompletedTensor.ext
    ((T.last (I.source.Left e) (I.source.Right e)).fst.comp I.fromLeft)
    (I.fromLeft.comp (CompletedTensor.map (ContinuousLinearMap.id ℂ _) T.fst))
    (fun _ _ ↦ by simp [Paired.last,fromLeft])) x

theorem actionRight_mk (x) :
    (I.actionRight T h).fst (I.right.form.ker.mkQ (I.fromRight x)) =
    I.right.form.ker.mkQ (I.fromRight (CompletedTensor.map (ContinuousLinearMap.id ℂ _) T.fst x)) := by
  unfold actionRight
  rw [Paired.descend_fst]
  congr 1
  apply DFunLike.congr_fun (CompletedTensor.ext_left
    (((I.middle T h).last E U).fst.comp I.fromRight)
    (I.fromRight.comp (CompletedTensor.map (ContinuousLinearMap.id ℂ _) T.fst)) ?_) x
  intro a b j
  simp only [ContinuousLinearMap.comp_apply,fromRight,ContinuousLinearEquiv.coe_coe,
    CompletedTensor.assoc_pure,Paired.last,CompletedTensor.map_pure,ContinuousLinearMap.id_apply]
  change pureTensor a (I.target.proj i
      (CompletedTensor.map (ContinuousLinearMap.id ℂ F) T.fst (pureTensor b j))) = _
  rw [CompletedTensor.map_pure,ContinuousLinearMap.id_apply]

variable [IsTopologicalAddGroup E] [IsTopologicalAddGroup F] [IsTopologicalAddGroup J]
  [PolynormableSpace ℂ E] [PolynormableSpace ℂ F] [PolynormableSpace ℂ J]
  [FirstCountableTopology E] [FirstCountableTopology F] [FirstCountableTopology J]

/-- Equivariance of the canonical isomorphism for every pair of
contragredient operators on the remaining factor. -/
theorem intertwines
    {φ : I.LeftLift ≃L[ℂ] I.RightLift}
    (hφ : ∀ x, φ (I.left.form.ker.mkQ (I.fromLeft x)) = I.right.form.ker.mkQ (I.fromRight x))
    (x) : φ ((I.actionLeft T h).fst x) = (I.actionRight T h).fst (φ x) :=
  I.equivariant I.open_left.2 hφ _ _ _ (I.actionLeft_mk T h) (I.actionRight_mk T h) x

end Iterations
end BMSZ.Analysis
