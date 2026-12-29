import CombUnipotent.LeviExtension.CompactModelBoundHom
import CombUnipotent.Theory.OperatorAction

/-! # The image at one in the compact type calculation -/

noncomputable section
namespace BMSZ.Theory.LeviExtension

open WavefrontRow.Incidence.Germs
open scoped Classical

variable {E V G H S K W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [Group G] [Group S] [Group H] [Group K]
    [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]

/-- Full compact covariance, including overlaps that are represented
by a product of the two groups. -/
def chartWeights (i : K →* H) (ι : G →* H) (η : S →* H)
    (θ : S → ℂ) (π : G →* (E →L[ℂ] E)) (T : K →* Module.End ℂ V) :
    Submodule ℂ (V →ₗ[ℂ] E) where
  carrier := {p | ∀ g s k, ι g * η s = i k → ∀ v, p (T k v) = θ s • π g (p v)}
  zero_mem' := by intro g s k _ v; simp
  add_mem' := by
    intro p q hp hq g s k e v
    change p (T k v) + q (T k v) = θ s • π g (p v + q v)
    rw [hp g s k e,hq g s k e,map_add,smul_add]
  smul_mem' := by
    intro c p hp g s k e v
    change c • p (T k v) = θ s • π g (c • p v)
    rw [hp g s k e,map_smul,smul_comm]

/-- Evaluation of the actual compact intertwiners on the given
section space. -/
def typeImage (R : K →* (W →L[ℂ] W)) (T : K →* Module.End ℂ V)
    (e : W →L[ℂ] E) : Submodule ℂ (V →ₗ[ℂ] E) where
  carrier := {p | ∃ a : V →ₗ[ℂ] W,
    (∀ k v, a (T k v) = R k (a v)) ∧ ∀ v, e (a v) = p v}
  zero_mem' := ⟨0,by simp,by simp⟩
  add_mem' := by
    rintro p q ⟨a,ha,hp⟩ ⟨b,hb,hq⟩
    exact ⟨a+b,fun k v ↦ by simp only [LinearMap.add_apply,ha,hb,map_add],
      fun v ↦ by simp only [LinearMap.add_apply,map_add,hp,hq]⟩
  smul_mem' := by
    rintro c p ⟨a,ha,hp⟩
    refine ⟨c • a,fun k v ↦ ?_,fun v ↦ ?_⟩
    · simp only [LinearMap.smul_apply,ha,map_smul]
    · simp only [LinearMap.smul_apply,map_smul,hp]

variable {i : K →* H} {ι : G →* H} {η : S →* H}
    {θ : S → ℂ} {π : G →* (E →L[ℂ] E)} {T : K →* Module.End ℂ V}

theorem typeImage_le {R : K →* (W →L[ℂ] W)} {e : W →L[ℂ] E}
    (he : ∀ g s k, ι g * η s = i k → ∀ w, e (R k w) = θ s • π g (e w)) :
    typeImage R T e ≤ chartWeights i ι η θ π T := by
  rintro p ⟨a,ha,hp⟩ g s k h v
  rw [← hp,ha,he g s k h,hp]

theorem chartWeights_finite [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    [T2Space E] [FiniteDimensional ℂ V] (i : K →* H) (ι : G →* H)
    {L : Subgroup G} (hi : ∀ l : L, ∃ k, ι l = i k)
    (ht : θ 1 = 1) (ha : Column.Admissible L (action π)) :
    FiniteDimensional ℂ (chartWeights i ι η θ π T) := by
  choose j hj using hi
  apply finite_intertwiners ha (fun l ↦ T (j l))
  intro p hp l v
  have h := hp l 1 (j l) (by rw [map_one,mul_one,hj]) v
  rw [ht,one_smul] at h
  exact h

end BMSZ.Theory.LeviExtension
