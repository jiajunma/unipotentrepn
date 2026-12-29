import CombUnipotent.Symmetric.MarkedSmoothActionTests
import CombUnipotent.Symmetric.MarkedSmoothActionDerivatives

/-! # Real smoothness and differentials on the full test algebra -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ.Counting.Continuation.AV
open scoped LieGroup Manifold ContDiff

variable {A : SmoothGroup}

theorem smooth_coefficient_iff (f : A.G → ℂ) :
    ContMDiff 𝓘(ℝ,A.E) 𝓘(ℝ,ℂ) ∞ f ↔ ∀ X : A.lie, ∃! z, A.Differential X f z := by
  constructor
  · intro hf X
    let u : A.Test := ⟨_, smooth_coefficient_re f hf⟩
    let v : A.Test := ⟨_, smooth_coefficient_im f hf⟩
    have h : A.Differential X f ((X u 1 : ℂ) + Complex.I * X v 1) :=
      ⟨u, v, coefficient_parts f, rfl⟩
    exact ⟨_, h, fun _ h' ↦ complex_differential_unique h' h⟩
  · intro hf
    obtain ⟨_, u, v, hu, _⟩ := (hf 0).exists
    exact (funext hu).symm ▸ smooth_coefficient_pair u v

variable {U : Type} [AddCommGroup U] [Module ℂ U] (ρ : Representation ℂ A.G U)

def SmoothCoefficients : Prop :=
  ∀ v (L : Dual ℂ U), ContMDiff 𝓘(ℝ,A.E) 𝓘(ℝ,ℂ) ∞ (fun g ↦ L (ρ g v))

theorem derived_smooth {d : A.lie → End ℂ U} (h : DerivedCoefficients ρ d) :
    SmoothCoefficients ρ := by
  intro v L
  apply (smooth_coefficient_iff _).mpr
  exact fun X ↦ ⟨_, h X v L, fun _ k ↦ complex_differential_unique k (h X v L)⟩

theorem point_operator [FiniteDimensional ℂ U] (X : A.lie)
    (F : U → Dual ℂ U → ℂ)
    (hF : ∀ v (L : Dual ℂ U), A.Differential X (fun a ↦ L (ρ a v)) (F v L)) :
    ∃ T : End ℂ U, ∀ v (L : Dual ℂ U), L (T v) = F v L := by
  have h (v : U) : ∃ w : U, ∀ L : Dual ℂ U, L w = F v L :=
    complex_dual_representable (F v)
      (point_dual_add ρ X F hF v) (point_dual_scale ρ X F hF v)
  choose t ht using h
  have ha (u v : U) : t (u + v) = t u + t v := by
    apply vector_dual_eq
    intro L
    rw [map_add, ht, ht, ht, point_vector_add ρ X F hF]
  have hs (c : ℂ) (v : U) : t (c • v) = c • t v := by
    apply vector_dual_eq
    intro L
    rw [map_smul, smul_eq_mul, ht, ht, point_vector_scale ρ X F hF]
  exact ⟨{ toFun := t, map_add' := ha, map_smul' := hs }, ht⟩

end BMSZ.Counting.Symmetric.Marked.Cartan
