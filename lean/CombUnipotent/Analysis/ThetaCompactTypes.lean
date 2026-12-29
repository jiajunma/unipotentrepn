import CombUnipotent.Analysis.ThetaAlgebraicAverage

/-!
# Finite multiplicities and compact intertwiners

A finite-dimensional algebraic test representation need not be given
a topology. Use only those coefficients that are continuous.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.HarishChandra
open MeasureTheory Module LinearMap QuotientDual StarExact
open scoped ComplexConjugate TensorProduct

variable {K G X V W E : Type} [Group K] [Group G]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup E] [Module ℂ E]

def FiniteTypes (r : K →* Module.End ℂ X) : Prop :=
  ∀ {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (τ : K →* Module.End ℂ W), ∃ S : Submodule ℂ X, FiniteDimensional ℂ S ∧
      ∀ f : W →ₗ[ℂ] X, (∀ k w, f (τ k w) = r k (f w)) → ∀ w, f w ∈ S

section Average
variable [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K]
  [BorelSpace K] (dk : Measure K) [IsFiniteMeasure dk] [dk.IsOpenPosMeasure]

theorem type_kernel [FiniteDimensional ℂ W] (τ : K →* Module.End ℂ W) :
    ∃ κ : K → ℂ, Continuous κ ∧ FiniteKernel κ ∧
    ∀ (L : Dual ℂ W) (w : W), Continuous (fun k ↦ L (τ k w)) →
      L w = ∫ k, κ k * L (τ k w) ∂dk := by
  let D : Dual ℂ (Module.End ℂ W) →ₗ[ℂ] K → ℂ := LinearMap.pi fun k ↦
    LinearMap.applyₗ (R := ℂ) (τ k)
  let C : Submodule ℂ (K → ℂ) := {
    carrier := {f | Continuous f}
    zero_mem' := continuous_const
    add_mem' := fun ha hb ↦ Continuous.add ha hb
    smul_mem' := fun a _ hf ↦ continuous_const.smul hf }
  let S := LinearMap.range D ⊓ C
  have : FiniteDimensional ℂ S := Submodule.finiteDimensional_of_le
    (show S ≤ LinearMap.range D from inf_le_left)
  have hs (g) (hg : g ∈ S) : Continuous g := hg.2
  obtain ⟨φ,hφ,he⟩ := QuotientDual.kernel dk S hs
  refine ⟨fun k ↦ conj (φ k),(hs φ hφ).star,OpenCell.Kernels.conjugate ?_,?_⟩
  · apply OpenCell.Kernels.of_finite (Submodule.FG.of_finite (N := S))
    intro a
    refine ⟨?_,(hs φ hφ).comp (continuous_id.mul continuous_const)⟩
    obtain ⟨F,hF⟩ := hφ.1
    refine ⟨F.comp (LinearMap.mulRight ℂ (τ a)),?_⟩
    funext k
    change F (τ k * τ a) = φ (k*a)
    rw [← map_mul]
    exact congrFun hF (k*a)
  intro L w hc
  have hg : (fun k ↦ L (τ k w)) ∈ S :=
    ⟨⟨L.comp (LinearMap.applyₗ (R := ℂ) w),rfl⟩,hc⟩
  simpa only [map_one,one_apply_eq_self] using he _ hg

variable [TopologicalSpace E] [IsTopologicalAddGroup E] [SeparatingDual ℂ E]
    {i : K →* G} {π : G →* (E →L[ℂ] E)} {dk : Measure K}
    [IsFiniteMeasure dk] [dk.IsOpenPosMeasure] [dk.IsInvInvariant]

theorem finite_types (ha : Admissible dk i π)
    (hc : ∀ x, Continuous fun k ↦ π (i k) x) : FiniteTypes (action i π) := by
  intro W _ _ _ τ
  obtain ⟨κ,hκ,hf,he⟩ := type_kernel dk τ
  obtain ⟨S,hS,hs⟩ := ha _ (hκ.comp continuous_inv) (inverse_kernel hf)
  refine ⟨S,hS,?_⟩
  intro f h w
  obtain ⟨y,hy,hy'⟩ := hs (f w)
  have hm : f w = y := by
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
    intro P
    have H (k : K) : P (f (τ k w)) = P (π (i k) (f w)) := congrArg P (h k w)
    have h₁ := he (P.toLinearMap.comp f) w (by
      simp only [LinearMap.comp_apply,ContinuousLinearMap.coe_coe,H]
      exact P.continuous.comp (hc _))
    simp only [LinearMap.comp_apply,ContinuousLinearMap.coe_coe,H] at h₁
    rw [h₁,hy',← integral_inv_eq_self (fun k ↦ κ k * P (π (i k) (f w))) dk]
    simp only [map_inv,Function.comp_apply]
  exact hm.symm ▸ hy

end Average

def tensorAction (s : K →* Module.End ℂ V) (r : K →* Module.End ℂ X) :
    K →* Module.End ℂ (V ⊗[ℂ] X) where
  toFun k := TensorProduct.map (s k) (r k)
  map_one' := by
    rw [map_one,map_one]
    ext
    simp
  map_mul' a b := by
    rw [map_mul,map_mul]
    ext
    simp [mul_apply_eq_comp]

def post (V : Type) [AddCommGroup V] [Module ℂ V] (j : X →ₗ[ℂ] E) :
    (V →ₗ[ℂ] X) →ₗ[ℂ] (V →ₗ[ℂ] E) where
  toFun f := j.comp f
  map_add' := by intros;ext;simp
  map_smul' := by intros;ext;simp

theorem post_apply (j : X →ₗ[ℂ] E) (f : V →ₗ[ℂ] X) (v : V) :
    post V j f v = j (f v) := rfl

theorem FiniteTypes.hom [FiniteDimensional ℂ V] {r : K →* Module.End ℂ X}
    (h : FiniteTypes r) (s : K →* Module.End ℂ V) : FiniteTypes (homAction s r) := by
  intro W _ _ _ τ
  obtain ⟨S,hS,hs⟩ := h (tensorAction τ s)
  refine ⟨LinearMap.range (post V S.subtype),inferInstance,?_⟩
  intro F hF w
  have hm : ∀ v, F w v ∈ S := by
    intro v
    have hi (k) (z : W ⊗[ℂ] V) :
        TensorProduct.lift F (tensorAction τ s k z) = r k (TensorProduct.lift F z) := by
      induction z using TensorProduct.inductionOn with
      | add u z hu hz => rw [map_add,map_add,hu,hz,map_add,map_add]
      | tmul x y =>
        change TensorProduct.lift F (TensorProduct.map (τ k) (s k) _) = _
        rw [TensorProduct.map_tmul,TensorProduct.lift.tmul,TensorProduct.lift.tmul,hF,
          homAction_apply]
        have e : s k⁻¹ (s k y) = y := by
          change (s k⁻¹ * s k) y = y
          rw [← map_mul,inv_mul_cancel,map_one]
          rfl
        rw [e]
    exact hs _ hi (w ⊗ₜ[ℂ] v)
  exact ⟨(F w).codRestrict S hm,rfl⟩

end BMSZ.Analysis.SectionTen.HarishChandra
