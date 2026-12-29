import CombUnipotent.LeviExtension.CompactModelOrbit
import CombUnipotent.LeviExtension.CompactModelProjection
import CombUnipotent.LeviExtension.CompactModelSampling
import CombUnipotent.LeviExtension.CompactModelWeights

/-! # Recovering a compact vector coefficient from one finite test -/

noncomputable section
namespace BMSZ.Theory.LeviExtension

open WavefrontRow.Incidence.Germs.Column
open scoped Classical

variable {K E : Type} [Group K] [AddCommGroup E] [Module ℂ E]
    {f : K → E}

variable [TopologicalSpace K] [IsTopologicalGroup K] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [SeparatingDual ℂ E]

/-- Each algebraic functional on the translation span is a finite
linear combination of continuous scalar evaluations on that span. -/
theorem vectorAction_continuous (hf : f ∈ compactCoefficients K E) :
    continuousTest (vectorAction f) := by
  have : FiniteDimensional ℂ (vectorOrbit f) := vectorOrbit_finite hf
  let L (i : K × (E →L[ℂ] ℂ)) : vectorOrbit f →ₗ[ℂ] ℂ :=
    i.2.toLinearMap.comp ((LinearMap.proj i.1).comp (vectorOrbit f).subtype)
  have hs (x : vectorOrbit f) (h : ∀ i, L i x = 0) : x = 0 := by
    apply Subtype.ext
    funext k
    change x.val k = 0
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
    intro l
    rw [map_zero]
    exact h (k,l)
  obtain ⟨J,hJ,s,v,_,hv⟩ := interpolate L hs ⊤
  intro x p
  have h (k : K) : p (vectorAction f k x) =
      ∑ j, L (s j) (vectorAction f k x) * p (v j) := by
    conv_lhs => rw [hv (vectorAction f k x) (Submodule.mem_top), map_sum]
    simp only [map_smul,smul_eq_mul]
  simp_rw [h]
  apply continuous_finsetSum
  intro j _
  have hc := vectorOrbit_continuous hf.1 x.prop
  exact ((s j).2.continuous.comp (hc.comp (continuous_const.mul continuous_id))).mul
    continuous_const

variable {G H S : Type} [Group G] [Group H] [Group S]
    {i : K →* H} {ι : G →* H} {η : S →* H} {θ : S → ℂ}
    {π : G →* (E →L[ℂ] E)}

omit [TopologicalSpace K] [IsTopologicalGroup K] [ContinuousSMul ℂ E]
  [SeparatingDual ℂ E] in
/-- The overlap test also holds on every right translate. -/
theorem vectorOrbit_weight
    (h : ∀ g s k, ι g * η s = i k → ∀ x, f (k*x) = θ s • π g (f x)) :
    (LinearMap.proj 1).comp (vectorOrbit f).subtype ∈
      chartWeights i ι η θ π (vectorAction f) := by
  intro g s k e u
  change u.val (1*k) = θ s • π g (u.val 1)
  rw [one_mul]
  obtain ⟨u,hu⟩ := u
  change u k = θ s • π g (u 1)
  induction hu using Submodule.span_induction with
  | mem _ ha =>
    obtain ⟨l,rfl⟩ := ha
    change f (k*l) = θ s • π g (f (1*l))
    rw [one_mul,h g s k e]
  | zero => simp
  | add _ _ _ _ ha hb => rw [Pi.add_apply, Pi.add_apply, ha,hb,map_add,smul_add]
  | smul c _ _ ha => rw [Pi.smul_apply,Pi.smul_apply,ha,map_smul,smul_comm]

end BMSZ.Theory.LeviExtension
