import CombUnipotent.Analysis.IntegralGoodTwist
import CombUnipotent.Analysis.IntegralMarkCharacterQuadratic

/-! # Twisting a good filtration and its graded compact action -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit.Characters
open Module LinearMap BMSZ.Orbit BMSZ.Orbit.Jordan

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {g : V ≃ₗ[ℂ] V} {h : W ≃ₗ[ℂ] W} {x : Module.End ℂ V} {y : Module.End ℂ W}
  {U : Submodule ℂ V} {Z : Submodule ℂ W} {n : ℕ} {a : ℂ} {E F : ILS}

open _root_.ILS
variable {p q r l : ℕ}

open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.Moment
open BMSZ.Analysis.Symplectic

variable {M K : Type*} [AddCommGroup M] [Module ℂ M]

def scale (c : K → ℂ) (u : K → M →+ M) (k : K) : M →+ M := c k • u k

variable {X G I : Type*} [Group G] [TopologicalSpace G] [Fintype I] [Group K]
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [ContinuousSMul ℂ X]
  {t : G →* (X →L[ℂ] X)} {i : K →* G} {F : Layers V X} {P : Paths V G I}

omit [FiniteDimensional ℂ V] in
theorem filtered (hF : Layers.Good P i (⇑t) F) (hp : P.Doubles) (χ : UnitaryCharacter G)
    (hc : ∀ g, χ.val g * χ.val g = 1) {c : K → ℂ} (he : ∀ k, χ.val (i k) = c k) :
    ∃ h : Layers.Good P i (⇑(χ.twist t)) F, h.compact = scale c hF.compact := by
  let h : Layers.Good P i (⇑(χ.twist t)) F := hF.character hp χ.val hc
  refine ⟨h,funext fun k ↦ AddMonoidHom.ext fun z ↦ ?_⟩
  obtain ⟨v,rfl⟩ := F.lower.mkQ_surjective z
  change F.lower.mkQ (h.sequence k v) = c k • F.lower.mkQ (hF.sequence k v)
  rw [← map_smul]
  apply congrArg F.lower.mkQ
  apply Subtype.ext
  funext n
  change χ.val (i k) • t (i k) (v.val n) = c k • t (i k) (v.val n)
  rw [he]

end BMSZ.ClassicalSpace.PolarOrbit.Characters
