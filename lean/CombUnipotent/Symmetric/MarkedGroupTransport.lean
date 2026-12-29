import CombUnipotent.Symmetric.MarkedCommonLines

/-! # Conjugacy of diagonal subgroups determines a unique permutation of the lines -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Frame
open Module

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] {G : Type*} [Group G]
  {B C : Basis (Fin n) ℂ V} {ρ : G →* V ≃ₗ[ℂ] V} {g : G} {σ : S n}

def Conjugates (B C : Basis (Fin n) ℂ V) (ρ : G →* V ≃ₗ[ℂ] V) (g : G) : Prop :=
  ∀ k, k ∈ lineGroup B ρ ↔ g * k * g⁻¹ ∈ lineGroup C ρ

theorem Conjugates.inv (h : Conjugates B C ρ g) : Conjugates C B ρ g⁻¹ := by
  intro k
  simpa [mul_assoc] using (h (g⁻¹ * k * g)).symm

theorem Carries.maps (hg : Carries B C σ (ρ g)) {k : G} (hk : k ∈ lineGroup B ρ) :
    g * k * g⁻¹ ∈ lineGroup C ρ := by
  obtain ⟨z, hz⟩ := hk
  change diag B z = ρ k at hz
  refine ⟨z ∘ σ.symm, ?_⟩
  rw [map_mul, map_mul, map_inv, ← hz, hg.conjugate_diag]

theorem Carries.conjugates (hg : Carries B C σ (ρ g)) : Conjugates B C ρ g := by
  intro k
  refine ⟨hg.maps, fun hk ↦ ?_⟩
  have hi : Carries C B σ⁻¹ (ρ g⁻¹) := by rw [map_inv]; exact hg.inv
  simpa [mul_assoc] using hi.maps hk

theorem Conjugates.eigen (h : Conjugates B C ρ g) (i : Fin n)
    (k : G) (hk : k ∈ lineGroup C ρ) :
    ∃ a : ℂ, ρ k (ρ g (B i)) = a • ρ g (B i) := by
  have hm : ρ k * ρ g = ρ g * ρ (g⁻¹ * k * g) := by
    simp [map_mul, mul_assoc]
  have he : g⁻¹ * k * g ∈ lineGroup B ρ := by simpa using (h.inv k).mp hk
  obtain ⟨a, ha⟩ := (carries_one_iff B ρ _).mpr he i
  refine ⟨a, ?_⟩
  change (ρ k * ρ g) (B i) = _
  rw [hm]
  change ρ g (ρ (g⁻¹ * k * g) (B i)) = _
  rw [ha, map_smul, Equiv.Perm.one_apply]

theorem Conjugates.permutation (h : Conjugates B C ρ g) (hc : Separates C ρ) :
    ∃ σ : S n, Carries B C σ (ρ g) := by
  have he (i : Fin n) : ∃ (j : Fin n) (a : ℂˣ), ρ g (B i) = (a : ℂ) • C j := by
    refine hc.common_line ?_ (h.eigen i)
    exact (map_ne_zero_iff (ρ g) (ρ g).injective).mpr (B.ne_zero i)
  choose f a hf using he
  have hi : Function.Injective f := by
    intro i j hij
    apply label_eq B (a j).ne_zero (b := (a i : ℂ))
    apply (ρ g).injective
    rw [map_smul, map_smul, hf, hf, hij, smul_smul, smul_smul, mul_comm]
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi), fun i ↦ ⟨a i, hf i⟩⟩

theorem conjugate_iff_carries (hc : Separates C ρ) (B : Basis (Fin n) ℂ V) (g : G) :
    Conjugates B C ρ g ↔ ∃! σ : S n, Carries B C σ (ρ g) := by
  constructor
  · intro h
    obtain ⟨σ, hs⟩ := h.permutation hc
    exact ⟨σ, hs, fun _ ht ↦ ht.unique hs⟩
  · rintro ⟨_, h, _⟩
    exact h.conjugates

end BMSZ.Counting.Symmetric.Marked.Frame
