import CombUnipotent.Symmetric.MarkedDiagonal

/-! # Permutations and changes of scale between two numbered frames -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Frame
open Module

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  {B C D : Basis (Fin n) ℂ V} {σ τ : S n} {g h : V ≃ₗ[ℂ] V}

/-- The map carries each source line to its specified target line. -/
def Carries (B C : Basis (Fin n) ℂ V) (σ : S n) (g : V ≃ₗ[ℂ] V) : Prop :=
  ∀ i, ∃ t : ℂˣ, g (B i) = (t : ℂ) • C (σ i)

def transport (B C : Basis (Fin n) ℂ V) (σ : S n) (t : Fin n → ℂˣ) : V ≃ₗ[ℂ] V :=
  B.equiv ((C.reindex σ.symm).unitsSMul t) (Equiv.refl _)

theorem transport_apply (B C : Basis (Fin n) ℂ V) (σ : S n) (t : Fin n → ℂˣ)
    (i : Fin n) : transport B C σ t (B i) = (t i : ℂ) • C (σ i) := by
  rw [transport, Basis.equiv_apply, Equiv.refl_apply, Basis.unitsSMul_apply, Basis.reindex_apply]
  rfl

theorem carries_transport (B C : Basis (Fin n) ℂ V) (σ : S n) (t : Fin n → ℂˣ) :
    Carries B C σ (transport B C σ t) :=
  fun i ↦ ⟨t i, transport_apply B C σ t i⟩

theorem label_eq (B : Basis (Fin n) ℂ V) {i j : Fin n} {a b : ℂ}
    (ha : a ≠ 0) (he : a • B i = b • B j) : i = j := by
  by_contra h
  have ht := congrArg (fun v ↦ B.repr v i) he
  simp [B.repr_self, h, Ne.symm h, ha] at ht

theorem Carries.unique (hf : Carries B C σ g) (hk : Carries B C τ g) : σ = τ := by
  apply Equiv.ext
  intro i
  obtain ⟨a, ha⟩ := hf i
  obtain ⟨b, hb⟩ := hk i
  exact label_eq C a.ne_zero (ha.symm.trans hb)

theorem Carries.one (B : Basis (Fin n) ℂ V) : Carries B B 1 1 :=
  fun _ ↦ ⟨1, (one_smul ℂ _).symm⟩

theorem Carries.mul (hg : Carries C D σ g) (hh : Carries B C τ h) :
    Carries B D (σ * τ) (g * h) := by
  intro i
  obtain ⟨a, ha⟩ := hh i
  obtain ⟨b, hb⟩ := hg (τ i)
  refine ⟨a * b, ?_⟩
  change g (h (B i)) = (↑(a * b) : ℂ) • D (σ (τ i))
  rw [ha, map_smul, hb, smul_smul, Units.val_mul]

theorem Carries.inv (hg : Carries B C σ g) : Carries C B σ⁻¹ g⁻¹ := by
  intro i
  obtain ⟨j, rfl⟩ := σ.surjective i
  obtain ⟨a, ha⟩ := hg j
  refine ⟨a⁻¹, g.injective ?_⟩
  change g (g.symm (C (σ j))) = g ((↑a⁻¹ : ℂ) • B (σ.symm (σ j)))
  rw [g.apply_symm_apply, σ.symm_apply_apply, map_smul, ha, Units.val_inv_eq_inv_val,
    inv_smul_smul₀ a.ne_zero]

theorem carries_one_iff (B : Basis (Fin n) ℂ V) {G : Type*} [Group G]
    (ρ : G →* V ≃ₗ[ℂ] V) (k : G) : Carries B B 1 (ρ k) ↔ k ∈ lineGroup B ρ := by
  constructor
  · intro h
    choose z hz using h
    exact ⟨z, B.ext' fun i ↦ (diag_apply B z i).trans (hz i).symm⟩
  · rintro ⟨z, hz⟩
    change diag B z = ρ k at hz
    exact fun i ↦ ⟨z i, hz ▸ diag_apply B z i⟩

theorem Carries.conjugate_diag (hg : Carries B C σ g) (z : Fin n → ℂˣ) :
    g * diag B z * g⁻¹ = diag C (z ∘ σ.symm) := by
  rw [mul_inv_eq_iff_eq_mul]
  apply B.ext'
  intro i
  obtain ⟨c, hc⟩ := hg i
  change g (diag B z (B i)) = diag C (z ∘ σ.symm) (g (B i))
  rw [diag_apply, map_smul, hc, map_smul, diag_apply, Function.comp_apply,
    σ.symm_apply_apply, smul_smul, smul_smul, mul_comm]

end BMSZ.Counting.Symmetric.Marked.Frame
