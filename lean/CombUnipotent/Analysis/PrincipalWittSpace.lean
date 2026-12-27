import CombUnipotent.Analysis.PrincipalWittDatum

/-! # Topological groups defined by quaternionic skew forms -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Witt.Datum
open Real
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (A : Datum X)

theorem injective (g : A.G) : Function.Injective g := Function.LeftInverse.injective (A.inv_apply g)

theorem surjective (g : A.G) : Function.Surjective g := Function.RightInverse.surjective (A.apply_inv g)

theorem zero_apply (g : A.G) : g 0 = 0 := map_zero g.val.1

theorem add_apply (g : A.G) (x y : X) : g (x+y) = g x + g y := map_add g.val.1 _ _

theorem smul_apply (g : A.G) (t : ℝ) (x : X) : g (t • x) = t • g x := map_smul g.val.1 t x

theorem skew_J (x y : X) : A.dot (A.J x) y = -A.dot x (A.J y) := by
  have h := A.iso x (A.J y)
  rw [A.sq,map_neg] at h
  linarith

theorem nonneg (x : X) : 0 ≤ A.dot x x := by
  by_cases hx : x = 0
  · simp [hx]
  · exact (A.pos _ hx).le

theorem separate (x y : X) (h : ∀ z, A.dot x z = A.dot y z) : x = y := by
  by_contra hx
  have h₁ := A.pos _ (sub_ne_zero.mpr hx)
  simp only [map_sub,LinearMap.sub_apply,h x,h y,sub_self,lt_self_iff_false] at h₁

theorem g_cont : Continuous (fun p : A.G × X ↦ p.1 p.2) :=
  (continuous_subtypeVal.comp continuous_fst).fst.clm_apply continuous_snd

instance : IsTopologicalGroup A.G where
  continuous_mul := by
    have h : Continuous (fun p : A.G × A.G ↦
        (p.1.val.1.comp p.2.val.1,p.2.val.2.comp p.1.val.2)) := by fun_prop
    exact h.subtype_mk _
  continuous_inv := (continuous_swap.comp continuous_subtypeVal).subtype_mk _

variable [FiniteDimensional ℝ X]

def bilinear : X →L[ℝ] X →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun x := (A.dot x).toContinuousLinearMap
    map_add' x y := by ext; simp
    map_smul' c x := by ext; simp
  }

theorem dot_cont : Continuous (fun p : X × X ↦ A.dot p.1 p.2) :=
  (A.bilinear.continuous.comp continuous_fst).clm_apply continuous_snd

theorem J_cont : Continuous A.J := A.J.continuous_of_finiteDimensional

theorem R_cont (q : Quat) : Continuous (A.R q) := (A.R q).continuous_of_finiteDimensional

private theorem isClosed_setOf_forall {ι Y : Type*} [TopologicalSpace Y] {P : Y → ι → Prop}
    (h : ∀ i, IsClosed {y | P y i}) : IsClosed {y | ∀ i, P y i} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter h

theorem closed_G : IsClosed {p : End X × End X | A.Good p} := by
  have he : {p : End X × End X | A.Good p} =
      {p | ∀ x, p.2 (p.1 x) = x} ∩ {p | ∀ x, p.1 (p.2 x) = x} ∩
      {p | ∀ x y, A.dot (p.1 x) (A.J (p.1 y)) = A.dot x (A.J y)} ∩
      {p | ∀ q x, p.1 (A.R q x) = A.R q (p.1 x)} := by
    ext p
    exact ⟨fun h ↦ ⟨⟨⟨h.left,h.right⟩,h.skew⟩,h.comm⟩,
      fun h ↦ ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩⟩
  rw [he]
  refine IsClosed.inter (IsClosed.inter (IsClosed.inter ?_ ?_) ?_) ?_
  · exact isClosed_setOf_forall fun x ↦ isClosed_eq (by fun_prop) continuous_const
  · exact isClosed_setOf_forall fun x ↦ isClosed_eq (by fun_prop) continuous_const
  · refine isClosed_setOf_forall fun x ↦ isClosed_setOf_forall fun y ↦ ?_
    have h : Continuous (fun p : End X × End X ↦ (p.1 x,A.J (p.1 y))) :=
      (continuous_fst.clm_apply continuous_const).prodMk
        (A.J_cont.comp (continuous_fst.clm_apply continuous_const))
    exact isClosed_eq (A.dot_cont.comp h) continuous_const
  · refine isClosed_setOf_forall fun q ↦ isClosed_setOf_forall fun x ↦ ?_
    exact isClosed_eq (continuous_fst.clm_apply continuous_const)
      ((A.R_cont q).comp (continuous_fst.clm_apply continuous_const))

instance : LocallyCompactSpace A.G := A.closed_G.locallyCompactSpace

theorem closed_K : IsClosed (A.K : Set A.G) := by
  change IsClosed {g : A.G | ∀ x y, A.dot (g x) (g y) = A.dot x y}
  refine isClosed_setOf_forall fun x ↦ isClosed_setOf_forall fun y ↦ ?_
  have h : Continuous (fun g : A.G ↦ (g x,g y)) :=
    (continuous_subtypeVal.fst.clm_apply continuous_const).prodMk
      (continuous_subtypeVal.fst.clm_apply continuous_const)
  exact isClosed_eq (A.dot_cont.comp h) continuous_const

end BMSZ.Analysis.Principal.Model.Witt.Datum
