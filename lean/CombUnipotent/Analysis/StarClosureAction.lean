import CombUnipotent.Analysis.StarClosureFull

/-!
# Residual equivariance of the exchange

An operator on the final oscillator commuting with the small group
passes to both quotients. The same exchange intertwines all of them.
-/

noncomputable section
namespace BMSZ.Analysis.StarExact
open CompletedTensor

section Full
variable {G X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [ContinuousConstSMul ℂ X]

theorem full_t2 (a : G → X →L[ℂ] X) : T2Space (Full a) := by
  have : IsClosed (relations a : Set X) := relations_closed a
  exact inferInstanceAs (T2Space (X ⧸ relations a))

end Full
attribute [local instance] full_t2

section Pure
variable {G E F Y : Type*}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [T2Space Y]
  {π : G → E →L[ℂ] E} {a : G → F →L[ℂ] F}

theorem full_ext (f g : Full (diagonal π a) →L[ℂ] Y)
    (h : ∀ x y, f (proj (diagonal π a) (pureTensor x y)) =
      g (proj (diagonal π a) (pureTensor x y))) : f = g := by
  have ht := CompletedTensor.ext (f.comp (proj (diagonal π a)))
    (g.comp (proj (diagonal π a))) h
  ext z
  obtain ⟨u,rfl⟩ := (relations (diagonal π a)).mkQ_surjective z
  exact DFunLike.congr_fun ht u

variable (π a) (v : F →L[ℂ] F) (hv : ∀ g x, v (a g x) = a g (v x))

def second (hv : ∀ g x, v (a g x) = a g (v x)) :
    Full (diagonal π a) →L[ℂ] Full (diagonal π a) :=
  induced (diagonal π a) (fun _ : Unit ↦ map (ContinuousLinearMap.id ℂ E) v)
    (by
      intro _ g w
      let m := map (ContinuousLinearMap.id ℂ E) v
      have he : m.comp (diagonal π a g) = (diagonal π a g).comp m :=
        CompletedTensor.ext _ _ (fun x y ↦ by simp [m,diagonal,hv])
      exact DFunLike.congr_fun he w) ()

theorem second_pure (x y) :
    second π a v hv (proj (diagonal π a) (pureTensor x y)) =
      proj (diagonal π a) (pureTensor x (v y)) := by
  change proj _ (map (ContinuousLinearMap.id ℂ E) v (pureTensor x y)) = _
  rw [CompletedTensor.map_pure]
  rfl

end Pure

variable {G H E F J : Type*}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  [AddCommGroup J] [Module ℂ J] [TopologicalSpace J]
  (π : G → E →L[ℂ] E) (a : G → F →L[ℂ] F) (b : H → F →L[ℂ] F) (c : H → J →L[ℂ] J)
  (hc : ∀ g h x, a g (b h x) = b h (a g x))
  (v : J →L[ℂ] J) (hv : ∀ h z, v (c h z) = c h (v z))

theorem small_pure (g x y) :
    small a b c hc g (proj (diagonal b c) (pureTensor x y)) =
      proj (diagonal b c) (pureTensor (a g x) y) := by
  change proj _ (map (a g) (ContinuousLinearMap.id ℂ J) (pureTensor x y)) = _
  rw [CompletedTensor.map_pure]
  rfl

theorem small_commutes (g z) :
    second b c v hv (small a b c hc g z) = small a b c hc g (second b c v hv z) := by
  have he : (second b c v hv).comp (small a b c hc g) =
      (small a b c hc g).comp (second b c v hv) :=
    full_ext _ _ (fun x y ↦ by simp only [ContinuousLinearMap.comp_apply,second_pure,small_pure])
  exact DFunLike.congr_fun he z

theorem full_exchange_equivariant
    (f : Full (diagonal π (small a b c hc)) ≃L[ℂ] Full (diagonal (first π a b hc) c))
    (hf : ∀ x y z, f (proj (diagonal π (small a b c hc))
          (pureTensor x (proj (diagonal b c) (pureTensor y z)))) =
        proj (diagonal (first π a b hc) c)
          (pureTensor (proj (diagonal π a) (pureTensor x y)) z))
    (w : Full (diagonal π (small a b c hc))) :
    f (second π _ (second b c v hv) (small_commutes a b c hc v hv) w) =
      second (first π a b hc) c v hv (f w) := by
  let r := small a b c hc
  let u := second π r (second b c v hv) (small_commutes a b c hc v hv)
  let m := second (first π a b hc) c v hv
  let L := f.toContinuousLinearMap.comp u
  let R := m.comp f.toContinuousLinearMap
  suffices L = R from DFunLike.congr_fun this w
  apply full_ext
  intro x z
  let i := (proj (diagonal π r)).comp (fixedLeft x)
  have he : L.comp i = R.comp i := by
    refine full_ext _ _ (fun y z ↦ ?_)
    simp only [L,R,i,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      fixedLeft_apply,u,m,r,second_pure,hf]
  simpa only [i,ContinuousLinearMap.comp_apply,fixedLeft_apply] using DFunLike.congr_fun he z

end BMSZ.Analysis.StarExact
