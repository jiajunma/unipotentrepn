import CombUnipotent.Analysis.StarClosurePi

/-!
# Full lifts built from the closed span of differences

For two commuting actions the Hausdorff coinvariant quotient itself
provides a first stage. Applying this to both pairs of factors leaves
no first-stage exactness assumptions.
-/

noncomputable section
namespace BMSZ.Analysis.StarExact
open CompletedTensor

variable {G H X : Type*} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [ContinuousConstSMul ℂ X]

abbrev Full (a : H → X →L[ℂ] X) := X ⧸ relations a

theorem full_smul (a : H → X →L[ℂ] X) : ContinuousConstSMul ℂ (Full a) := by
  refine ⟨fun c ↦ ?_⟩
  rw [(relations a).isQuotientMap_mkQ.continuous_iff]
  exact (relations a).continuous_mkQ.comp (continuous_const_smul c)

attribute [local instance] full_smul

def proj (a : H → X →L[ℂ] X) : X →L[ℂ] Full a :=
  ⟨(relations a).mkQ,(relations a).continuous_mkQ⟩

def induced (a : H → X →L[ℂ] X) (b : G → X →L[ℂ] X)
    (h : ∀ g l x, b g (a l x) = a l (b g x)) (g : G) : Full a →L[ℂ] Full a :=
  (relations a).liftQL ((proj a).comp (b g)) (by
    intro x hx
    have hv : b g x ∈ relations a :=
      map_relations (a := a) (b := a) (b g) (h g) hx
    exact (Submodule.Quotient.mk_eq_zero _).mpr hv)

theorem canonical_stage (a : H → X →L[ℂ] X) (b : G → X →L[ℂ] X)
    (h : ∀ g l x, b g (a l x) = a l (b g x)) :
    Stage a b (proj a) (induced a b h) :=
  ⟨(relations a).mkQ_surjective,(relations a).isOpenMap_mkQ,
    Submodule.ker_mkQ _,fun _ _ ↦ rfl⟩

variable {E F J : Type*}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  [AddCommGroup J] [Module ℂ J] [TopologicalSpace J]
  (π : G → E →L[ℂ] E) (a : G → F →L[ℂ] F) (b : H → F →L[ℂ] F) (c : H → J →L[ℂ] J)
  (hc : ∀ g h x, a g (b h x) = b h (a g x))

def diagonal (π : G → E →L[ℂ] E) (a : G → F →L[ℂ] F) (g : G) :
    CompletedTensor E F →L[ℂ] CompletedTensor E F := map (π g) (a g)

include hc in
theorem right_commutes (g : G) (h : H) (w : CompletedTensor F J) :
    map (a g) (ContinuousLinearMap.id ℂ J) (diagonal b c h w) =
      diagonal b c h (map (a g) (ContinuousLinearMap.id ℂ J) w) := by
  let m := map (a g) (ContinuousLinearMap.id ℂ J)
  have he : m.comp (diagonal b c h) = (diagonal b c h).comp m :=
    CompletedTensor.ext _ _ (fun x y ↦ by simp [m,diagonal,hc])
  exact DFunLike.congr_fun he w

include hc in
theorem left_commutes (h : H) (g : G) (w : CompletedTensor E F) :
    map (ContinuousLinearMap.id ℂ E) (b h) (diagonal π a g w) =
      diagonal π a g (map (ContinuousLinearMap.id ℂ E) (b h) w) := by
  let m := map (ContinuousLinearMap.id ℂ E) (b h)
  have he : m.comp (diagonal π a g) = (diagonal π a g).comp m :=
    CompletedTensor.ext _ _ (fun x y ↦ by simp [m,diagonal,hc])
  exact DFunLike.congr_fun he w

/-- Action on the small quotient occurring in the k−2 summands. -/
def small (hc : ∀ g h x, a g (b h x) = b h (a g x)) := induced (diagonal b c)
  (fun g ↦ map (a g) (ContinuousLinearMap.id ℂ J)) (right_commutes a b c hc)

/-- Residual action on the first full lift. -/
def first (hc : ∀ g h x, a g (b h x) = b h (a g x)) := induced (diagonal π a)
  (fun h ↦ map (ContinuousLinearMap.id ℂ E) (b h)) (left_commutes π a b hc)

variable [IsTopologicalAddGroup E] [IsTopologicalAddGroup F] [IsTopologicalAddGroup J]
  [PolynormableSpace ℂ E] [PolynormableSpace ℂ F] [PolynormableSpace ℂ J]
  [FirstCountableTopology E] [FirstCountableTopology F] [FirstCountableTopology J]

theorem full_exchange :
    ∃ f : Full (diagonal π (small a b c hc)) ≃L[ℂ] Full (diagonal (first π a b hc) c),
      ∀ x y z, f (proj (diagonal π (small a b c hc))
          (pureTensor x (proj (diagonal b c) (pureTensor y z)))) =
        proj (diagonal (first π a b hc) c)
          (pureTensor (proj (diagonal π a) (pureTensor x y)) z) :=
  tensor_exchange
    (canonical_stage (fun h ↦ map (b h) (c h))
      (fun g ↦ map (a g) (ContinuousLinearMap.id ℂ J)) (right_commutes a b c hc))
    (canonical_stage (fun g ↦ map (π g) (a g))
      (fun h ↦ map (ContinuousLinearMap.id ℂ E) (b h)) (left_commutes π a b hc))

end BMSZ.Analysis.StarExact
