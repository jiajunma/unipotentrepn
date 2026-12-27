import CombUnipotent.Analysis.PositiveRealUnitary
import CombUnipotent.Analysis.StarExactDouble

/-!
# The target action on the full lift

Commutation of the two oscillator actions gives the target representation
on the Hausdorff coinvariants. The quotient projection to the integral lift
is equivariant on representatives.
-/

noncomputable section
namespace BMSZ.Analysis.Positive.Target
open MeasureTheory Topology

variable {H G : Type*} [Group H]
  {E F U V : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  {A : G → Pairing E U} {B : G → Pairing F V}
  (T : Target H B) (ρ : G → E →L[ℂ] E) (σ : G → F →L[ℂ] F)
  (hcomm : ∀ h g y, T.act h (σ g y) = σ g (T.act h y))

/-- The defining submodule of the full Hausdorff lift. -/
abbrev rel := relations fun g ↦ CompletedTensor.map (ρ g) (σ g)

include hcomm in
theorem commuting (h : H) (g : G) (z : CompletedTensor E F) :
    T.onTensor E h (CompletedTensor.map (ρ g) (σ g) z) =
      CompletedTensor.map (ρ g) (σ g) (T.onTensor E h z) := by
  have he : (T.onTensor E h).comp (CompletedTensor.map (ρ g) (σ g)) =
      (CompletedTensor.map (ρ g) (σ g)).comp (T.onTensor E h) :=
    CompletedTensor.ext _ _ (fun x y ↦ by
      simp only [ContinuousLinearMap.comp_apply,CompletedTensor.map_pure,onTensor_pure,hcomm])
  exact congrArg (fun f : CompletedTensor E F →L[ℂ] CompletedTensor E F ↦ f z) he

include hcomm in
theorem stable (h : H) : rel ρ σ ≤ (rel ρ σ).comap (T.onTensor E h).toLinearMap :=
  StarExact.map_relations _ (T.commuting ρ σ hcomm h)

/-- The induced action is defined before imposing irreducibility. -/
def onFull :
    H →* ((CompletedTensor E F ⧸ rel ρ σ) →L[ℂ] (CompletedTensor E F ⧸ rel ρ σ)) where
  toFun h := ⟨(rel ρ σ).mapQ (rel ρ σ) (T.onTensor E h).toLinearMap
    (T.stable ρ σ hcomm h), (rel ρ σ).isQuotientMap_mkQ.continuous_iff.mpr
      ((rel ρ σ).continuous_mkQ.comp (T.onTensor E h).continuous)⟩
  map_one' := by
    ext z
    obtain ⟨x,rfl⟩ := (rel ρ σ).mkQ_surjective z
    change (rel ρ σ).mkQ (T.onTensor E 1 x) = (rel ρ σ).mkQ x
    rw [map_one]
    rfl
  map_mul' h k := by
    ext z
    obtain ⟨x,rfl⟩ := (rel ρ σ).mkQ_surjective z
    change (rel ρ σ).mkQ (T.onTensor E (h*k) x) =
      (rel ρ σ).mkQ (T.onTensor E h (T.onTensor E k x))
    rw [map_mul]
    rfl

@[simp] theorem onFull_mk (h : H) (x) :
    T.onFull ρ σ hcomm h ((rel ρ σ).mkQ x) = (rel ρ σ).mkQ (T.onTensor E h x) := rfl

variable [Group G] [MeasurableSpace G] [MeasurableMul G] {dg : Measure G}
  [dg.IsMulRightInvariant] {C : ℝ}
  {p : Seminorm ℂ (CompletedTensor E F)} {q : Seminorm ℂ (CompletedTensor U V)}
  (I : MatrixIntegral dg A B p q C)

/-- Equivariance of the specific projection obtained by Haar integration. -/
theorem projection (hρ : ∀ g k x u, A g (ρ k x) u = A (g * k) x u)
    (hσ : ∀ g k y v, B g (σ k y) v = B (g * k) y v) :
    ∃ f : (CompletedTensor E F ⧸ rel ρ σ) →L[ℂ] (CompletedTensor E F ⧸ I.form.ker),
      IsQuotientMap f ∧ IsOpenMap f ∧
      (∀ x, f ((rel ρ σ).mkQ x) = I.form.ker.mkQ x) ∧
      ∀ h z, f (T.onFull ρ σ hcomm h z) = T.onQuotient I h (f z) := by
  obtain ⟨f,hf,ho,he⟩ := I.coinvariant_quotient ρ σ hρ hσ
  refine ⟨f,hf,ho,he,fun h z ↦ ?_⟩
  obtain ⟨x,rfl⟩ := (rel ρ σ).mkQ_surjective z
  rw [onFull_mk,he,he,onQuotient_mk]

end BMSZ.Analysis.Positive.Target
