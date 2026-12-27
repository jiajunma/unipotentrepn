import CombUnipotent.Analysis.StarClosureStage

/-!
# Exchange on the three original tensor factors

The two first quotients are given on pairs of factors. We construct
the common three-factor presentation, including the associator, and
compute the comparison on every pure tensor.
-/

noncomputable section
namespace BMSZ.Analysis.StarExact
open CompletedTensor

theorem comm_pure {E F : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
    (x : E) (y : F) : CompletedTensor.comm (pureTensor x y) = pureTensor y x :=
  swap_pure x y

theorem comm_map {E F : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
    (f : E →L[ℂ] E) (g : F →L[ℂ] F) (x : CompletedTensor E F) :
    comm (map f g x) = map g f (comm x) := by
  have he : swap.comp (map f g) = (map g f).comp swap :=
    CompletedTensor.ext _ _ (fun u v ↦ by simp)
  exact DFunLike.congr_fun he x

variable {E F J U V G H : Type*}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [AddCommGroup J] [Module ℂ J] [TopologicalSpace J] [IsTopologicalAddGroup J]
  [PolynormableSpace ℂ E] [PolynormableSpace ℂ F] [PolynormableSpace ℂ J]
  [FirstCountableTopology E] [FirstCountableTopology F] [FirstCountableTopology J]
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U] [IsTopologicalAddGroup U]
  [ContinuousConstSMul ℂ U]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousConstSMul ℂ V]
  {π : G → E →L[ℂ] E} {a : G → F →L[ℂ] F} {b : H → F →L[ℂ] F} {c : H → J →L[ℂ] J}
  {r : G → U →L[ℂ] U} {s : H → V →L[ℂ] V}
  {q : CompletedTensor F J →L[ℂ] U} {p : CompletedTensor E F →L[ℂ] V}

attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable

/-- In Theorem 7.12(d) the pair F,J forms the oscillator with its
H-coinvariants U. The pair E,F has G-coinvariants V, the first full lift.
The second full lift is the H-coinvariant space of V tensored with J. -/
theorem tensor_exchange
    (d : Stage (fun h ↦ map (b h) (c h)) (fun g ↦ map (a g) (ContinuousLinearMap.id ℂ J)) q r)
    (e : Stage (fun g ↦ map (π g) (a g)) (fun h ↦ map (ContinuousLinearMap.id ℂ E) (b h)) p s) :
    ∃ f : (CompletedTensor E U ⧸ relations (fun g ↦ map (π g) (r g))) ≃L[ℂ]
      (CompletedTensor V J ⧸ relations (fun h ↦ map (s h) (c h))),
      ∀ x y z, f ((relations (fun g ↦ map (π g) (r g))).mkQ
          (pureTensor x (q (pureTensor y z)))) =
        (relations (fun h ↦ map (s h) (c h))).mkQ (pureTensor (p (pureTensor x y)) z) := by
  let iE := ContinuousLinearMap.id ℂ E
  let iJ := ContinuousLinearMap.id ℂ J
  let A := fun g ↦ map (π g) (map (a g) iJ)
  let B := fun h ↦ map iE (map (b h) (c h))
  let u : CompletedTensor E (CompletedTensor F J) ≃L[ℂ] CompletedTensor J (CompletedTensor E F) :=
    assoc.symm.trans comm
  have ha (g : G) (w) : u (A g w) =
      map iJ (map (π g) (a g)) (u w) := by
    change comm (assoc.symm (map (π g) (map (a g) iJ) w)) = _
    rw [assoc_symm_map,comm_map]
    rfl
  have hb (h : H) (w) : u (B h w) =
      map (c h) (map iE (b h)) (u w) := by
    change comm (assoc.symm (map iE (map (b h) (c h)) w)) = _
    rw [assoc_symm_map,comm_map]
    rfl
  have e' := (e.tensor c).precompose (a' := A) (b' := B) u ha hb
  have e'' := e'.postcompose comm (r' := fun h ↦ map (s h) (c h))
    (fun h x ↦ comm_map (c h) (s h) x)
  obtain ⟨f,hf⟩ := exchange (d.tensor π) e''
  refine ⟨f,fun x y z ↦ ?_⟩
  have he := hf (pureTensor x (pureTensor y z))
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,u,
    ContinuousLinearEquiv.trans_apply,assoc_symm_pure,CompletedTensor.map_pure,
    ContinuousLinearMap.id_apply] at he
  simpa only [comm_pure,CompletedTensor.map_pure,ContinuousLinearMap.id_apply] using he

end BMSZ.Analysis.StarExact
