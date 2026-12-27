import CombUnipotent.Analysis.StarExact
import CombUnipotent.Analysis.IntegralCoinvariants

/-!
# Functoriality of the actual coefficient integrals

The restriction map on the second factor need only be onto before
tensoring. No right inverse or exactness of completed dual tensors
is required for injectivity of the map of integral quotients.
-/

noncomputable section
namespace BMSZ.Analysis.StarExact

open MeasureTheory
variable {E F U V W Z : Type*}
  [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup Z] [Module ℂ Z]
  [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace U]
  [TopologicalSpace V] [TopologicalSpace W] [TopologicalSpace Z]
  {G : Type*} [MeasurableSpace G] {dg : Measure G}
  {A : G → Pairing E F} {B : G → Pairing U V} {C : G → Pairing W Z}
  {p : Seminorm ℂ (CompletedTensor E U)} {q : Seminorm ℂ (CompletedTensor F V)}
  {p' : Seminorm ℂ (CompletedTensor E W)} {q' : Seminorm ℂ (CompletedTensor F Z)}
  {c c' : ℝ} (I : MatrixIntegral dg A B p q c) (J : MatrixIntegral dg A C p' q' c')
  {i : U →L[ℂ] W} {r : Z →L[ℂ] V}

/-- The duality identity for the integrated forms, with a fixed first factor. -/
theorem integral_dual (h : ∀ g x z, C g (i x) z = B g x (r z)) :
    DualMap I.form J.form (CompletedTensor.map (ContinuousLinearMap.id ℂ E) i).toLinearMap
      (CompletedTensor.map (ContinuousLinearMap.id ℂ F) r).toLinearMap := by
  let L := CompletedTensor.map (ContinuousLinearMap.id ℂ E) i
  let R := CompletedTensor.map (ContinuousLinearMap.id ℂ F) r
  let P := J.form.comp L.toLinearMap
  let Q := (I.form.flip.comp R.toLinearMap).flip
  have hP : Continuous fun w : CompletedTensor E U × CompletedTensor F Z ↦ P w.1 w.2 :=
    J.continuous_form.comp (L.continuous.prodMap continuous_id)
  have hQ : Continuous fun w : CompletedTensor E U × CompletedTensor F Z ↦ Q w.1 w.2 :=
    I.continuous_form.comp (continuous_id.prodMap R.continuous)
  have he : P = Q := by
    refine tensor_ext P Q hP hQ (fun a x b z ↦ ?_)
    change J.form (L (pureTensor a x)) (pureTensor b z) =
      I.form (pureTensor a x) (R (pureTensor b z))
    simp only [L,R,CompletedTensor.map_pure,ContinuousLinearMap.id_apply,I.formula,J.formula,h]
  exact fun x z ↦ congrArg (fun D ↦ D x z) he

/-- In the situation of Theorem 7.12(d) the dual restriction on smooth
vectors suffices to detect every left-kernel class. -/
theorem integral_injective (h : ∀ g x z, C g (i x) z = B g x (r z))
    (hr : Function.Surjective r) :
    Function.Injective (integral_dual I J h).carries.map := by
  let d := integral_dual I J h
  apply d.carries.map_injective_iff.mpr
  refine le_antisymm (fun x hx ↦ ?_) d.carries
  refine (mem_radical I.form _).mpr fun y ↦ ?_
  refine CompletedTensor.induct (P := fun y ↦ I.form x y = 0) y
    (isClosed_eq (I.continuous_form.comp (continuous_const.prodMk continuous_id)) continuous_const)
    ?_ ?_
  · intro a v
    obtain ⟨z,rfl⟩ := hr v
    have he := (d x (pureTensor a z)).symm.trans ((mem_radical J.form _).mp hx _)
    simpa only [ContinuousLinearMap.coe_coe,CompletedTensor.map_pure,
      ContinuousLinearMap.id_apply] using he
  · intro y z hy hz
    rw [map_add,hy,hz,add_zero]

end BMSZ.Analysis.StarExact
