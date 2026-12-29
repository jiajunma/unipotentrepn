import CombUnipotent.Symmetric.MarkedSimpleAction

/-! # Central inversion and finite stable subspaces -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.FiniteIrrep
open Module BMSZ.Theory

theorem inv_mul_of_central {G K : Type} [Group G] [Group K] (i : K →* G)
    (hz : ∀ g k, Commute g (i k)) (a b : K) :
    (i (a * b))⁻¹ = (i a)⁻¹ * (i b)⁻¹ := by
  rw [map_mul, (hz (i a) b).eq, mul_inv_rev]

theorem inv_range {G K : Type} [Group G] [Group K] (i : K →* G) (X : Action G) (x : X.V) :
    (Set.range fun k ↦ X.act (i k)⁻¹ x) = Set.range fun k ↦ X.act (i k) x := by
  ext y
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k⁻¹, by simp⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k⁻¹, by simp⟩

theorem stable_sup {G : Type} [Group G] (X : Action G) (M N : Submodule ℂ X.V)
    (hm : ∀ g x, x ∈ M → X.act g x ∈ M) (hn : ∀ g x, x ∈ N → X.act g x ∈ N) (g : G) (z : X.V)
    (hz : z ∈ M ⊔ N) :
    X.act g z ∈ M ⊔ N := by
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hz
  rw [map_add]
  exact Submodule.add_mem_sup (hm g u hu) (hn g v hv)

theorem le_of_maximal_finite {G : Type} [Group G] (X : Action G) (M N : Submodule ℂ X.V)
    [FiniteDimensional ℂ M] [FiniteDimensional ℂ N] (hs : ∀ g x, x ∈ M ⊔ N → X.act g x ∈ M ⊔ N)
    (hmax : ∀ T : Submodule ℂ X.V, IsClosed (T : Set X.V) →
      (∀ g x, x ∈ T → X.act g x ∈ T) → FiniteDimensional ℂ T → ¬ M < T) :
    N ≤ M := by
  have hnot : ¬ M < M ⊔ N :=
    hmax (M ⊔ N) (Submodule.isClosed_of_finiteDimensional (M ⊔ N)) hs inferInstance
  have hle : M ⊔ N ≤ M := by
    by_contra h
    exact hnot (lt_of_le_not_ge le_sup_left h)
  exact le_trans le_sup_right hle

theorem finite_of_total {G : Type} [Group G] (X : Action G) (M : Submodule ℂ X.V)
    [FiniteDimensional ℂ M] (h : ∀ x : X.V, x ∈ M) :
    FiniteDimensional ℂ X.V := by
  apply FiniteDimensional.of_surjective M.subtype
  intro y
  exact ⟨⟨y, h y⟩, rfl⟩

end BMSZ.Counting.Symmetric.Marked.FiniteIrrep
