import CombUnipotent.Analysis.NativeCategory
import CombUnipotent.Analysis.OpenCellCompactOneParamAll
import CombUnipotent.Analysis.SymplecticTwists

/-! # Continuous unitary characters on the smooth category -/

noncomputable section
namespace BMSZ.Analysis.Symplectic.UnitaryCharacter
open OpenCell QuotientDual StarExact.Decay
open scoped ContDiff

variable {G : Type*} [Group G] [TopologicalSpace G] (γ : UnitaryCharacter G)

def inverse [IsTopologicalGroup G] : UnitaryCharacter G where
  val := ⟨⟨fun g ↦ γ.val g⁻¹, by simp⟩,fun g h ↦ by simp [mul_comm]⟩
  cont := γ.cont.comp continuous_inv
  unit g := γ.unit _

/-- Apply automatic smoothness to the two-dimensional real action
of a character. This also treats one-parameter subgroups in the cover. -/
theorem smooth (p : ℝ → G) (hp : Compact.Direction p) :
    ContDiff ℝ ∞ (fun t ↦ γ.val (p t)) := by
  let T : G →* (ℂ →L[ℝ] ℂ) :=
    { toFun := fun g ↦ γ.val g • ContinuousLinearMap.id ℝ ℂ
      map_one' := by rw [map_one,one_smul]; rfl
      map_mul' := by
        intro g h
        ext1 z
        change γ.val (g*h) • z = γ.val g • γ.val h • z
        rw [map_mul,mul_smul] }
  have ht : Continuous T := continuous_clm_apply.mpr fun z ↦ γ.cont.mul continuous_const
  have hs := (Compact.OneParam.smooth T ht hp).clm_apply (contDiff_const (c := (1:ℂ)))
  change ContDiff ℝ ∞ (fun t ↦ γ.val (p t) * 1) at hs
  simpa only [mul_one] using hs

variable {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] {π : G →* (E →L[ℂ] E)}

/-- Twisting preserves membership in every linear subspace at a fixed group element. -/
theorem twist_mem (M : Submodule ℂ E) (g : G) (x : E) :
    γ.twist π g x ∈ M ↔ π g x ∈ M := by
  constructor
  · intro hx
    have h := M.smul_mem (γ.val g⁻¹) hx
    change γ.val g⁻¹ • γ.val g • π g x ∈ M at h
    rwa [← mul_smul,← map_mul,inv_mul_cancel,map_one,one_smul] at h
  exact M.smul_mem _

theorem twist_finite {K : Type*} [Group K] (i : K →* G) :
    finiteSpace i (γ.twist π) = finiteSpace i π := by
  ext x
  change FiniteOrbit i (γ.twist π) x ↔ FiniteOrbit i π x
  have h : Submodule.span ℂ (Set.range fun k ↦ γ.twist π (i k) x) =
      Submodule.span ℂ (Set.range fun k ↦ π (i k) x) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨k,rfl⟩
      exact (γ.twist_mem _ _ _).mpr (Submodule.subset_span (Set.mem_range_self k))
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact (γ.twist_mem _ _ _).mp (Submodule.subset_span (Set.mem_range_self k))
  rw [FiniteOrbit, h]
  rfl

end BMSZ.Analysis.Symplectic.UnitaryCharacter
