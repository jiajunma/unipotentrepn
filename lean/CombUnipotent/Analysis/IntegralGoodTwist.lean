import CombUnipotent.Analysis.IntegralTenWeak
import CombUnipotent.Analysis.CompactVacuumComponent

/-! # Quadratic characters preserve the underlying graded module -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment
open Module QuotientDual

variable {K D I V X : Type*} [Group K] [Group D] [Fintype I]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [ContinuousSMul ℂ X]
  {i : K →* D} {t : D → X →L[ℂ] X}
  {P : Paths V D I} {F : Layers V X}

/-- Every line of a one-parameter group satisfies this doubling law. -/
def Paths.Doubles (P : Paths V D I) : Prop :=
  ∀ j x, P.line j (x+x) = P.line j x * P.line j x

def byCharacter (χ : D →* ℂ) (t : D → X →L[ℂ] X) (g : D) : X →L[ℂ] X :=
  χ g • t g

theorem Layers.Good.character (h : Layers.Good P i t F) (hp : P.Doubles)
    (χ : D →* ℂ) (hc : ∀ g, χ g * χ g = 1) :
    Layers.Good P i (byCharacter χ t) F := by
  refine ⟨?_,?_,?_,?_,h.finite,?_,h.good⟩
  · intro x
    simp [byCharacter,h.one]
  · intro g k x
    change χ (g*k) • t (g*k) x = χ g • t g (χ k • t k x)
    rw [map_mul,h.mul,map_smul,mul_smul]
  · obtain ⟨A,hA⟩ := h.differential
    have he (j : I) (x : ℝ) : χ (P.line j x) = 1 := by
      conv_lhs =>
        rw [show x = (x/2)+(x/2) by ring, hp j, map_mul, hc]
    refine ⟨⟨A.atLine,?_⟩,hA⟩
    intro j x L
    simpa only [byCharacter,he,one_smul] using A.deriv j x L
  · intro n k x hx
    exact (F.space n).smul_mem (χ (i k)) (h.stable n k x hx)
  · intro x hx
    unfold FiniteOrbit at hx
    apply h.exhaustive
    apply Submodule.finiteDimensional_of_le
      (S₂ := Submodule.span ℂ (Set.range fun k ↦ byCharacter χ t (i k) x))
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    let S := Submodule.span ℂ (Set.range fun k ↦ byCharacter χ t (i k) x)
    have hm : χ (i k) • (χ (i k) • t (i k) x) ∈ S :=
      S.smul_mem _ (Submodule.subset_span ⟨k,rfl⟩)
    rw [smul_smul,hc,one_smul] at hm
    exact hm

open Symplectic.Two.Fock

variable {C : ClassicalSpace V}

def determinant (π : D →* C.realGroup) : D →* ℂ :=
  (show C.realGroup →* ℂ from ⟨⟨full,full_one C⟩,full_mul⟩).comp π

theorem Layers.Good.determinant [FiniteDimensional ℂ V] (h : Layers.Good P i t F) (hp : P.Doubles)
    (π : D →* C.realGroup) :
    Layers.Good P i (byCharacter (Moment.determinant π) t) F :=
  h.character hp _ fun g ↦ full_square (π g)

end BMSZ.Analysis.SectionTen.Moment
