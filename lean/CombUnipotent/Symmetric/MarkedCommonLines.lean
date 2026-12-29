import CombUnipotent.Symmetric.MarkedTransport
import CombUnipotent.Symmetric.MarkedSeparation

/-! # Recovering the individual lines from the group that fixes all of them -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Frame
open Module

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] {G : Type*} [Group G]
  {B : Basis (Fin n) ℂ V} {ρ : G →* V ≃ₗ[ℂ] V}

/-- Distinct defining weights are distinguished by elements of the group. -/
def Separates (B : Basis (Fin n) ℂ V) (ρ : G →* V ≃ₗ[ℂ] V) : Prop :=
  ∀ ⦃i j : Fin n⦄, i ≠ j → ∃ (g : G) (z : Fin n → ℂˣ), ρ g = diag B z ∧ (z i : ℂ) ≠ (z j : ℂ)

theorem separates_of_torus {x : Marked n} {u : Bool}
    (h : ∀ z : x.torus u, ∃ g : G, ρ g = diag B z.val) :
    Separates B ρ := by
  intro i j hij
  obtain ⟨z, hz⟩ := x.separates u hij
  obtain ⟨g, hg⟩ := h z
  exact ⟨g, z.val, hg, hz⟩

theorem coord_diag (B : Basis (Fin n) ℂ V) (z : Fin n → ℂˣ) (v : V) (i : Fin n) :
    B.repr (diag B z v) i = (z i : ℂ) * B.repr v i := by
  have he : (B.coord i).comp (diag B z).toLinearMap = (z i : ℂ) • B.coord i := by
    apply B.ext
    intro j
    change B.repr (diag B z (B j)) i = (z i : ℂ) * B.repr (B j) i
    rw [diag_apply, map_smul, Finsupp.smul_apply, smul_eq_mul, B.repr_self_apply]
    split
    · subst j
      rfl
    · simp
  exact DFunLike.congr_fun he v

theorem coord_eigenvalue {z : Fin n → ℂˣ} {v : V} {a : ℂ}
    (he : diag B z v = a • v) {i : Fin n} (hi : B.repr v i ≠ 0) : (z i : ℂ) = a := by
  apply mul_right_cancel₀ hi
  rw [← coord_diag, he, map_smul, Finsupp.smul_apply, smul_eq_mul]

theorem Separates.common_line (h : Separates B ρ) {v : V} (hv : v ≠ 0)
    (he : ∀ k ∈ lineGroup B ρ, ∃ a : ℂ, ρ k v = a • v) :
    ∃ (i : Fin n) (t : ℂˣ), v = (t : ℂ) • B i := by
  have hn : ∃ i, B.repr v i ≠ 0 := by
    by_contra! ha
    apply hv
    apply B.repr.injective
    rw [map_zero]
    exact Finsupp.ext ha
  obtain ⟨i, hi⟩ := hn
  refine ⟨i, Units.mk0 _ hi, B.repr.injective ?_⟩
  apply Finsupp.ext
  intro j
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, B.repr_self_apply]
  by_cases hij : i = j
  · subst j
    simp
  rw [if_neg hij, mul_zero]
  by_contra hj
  obtain ⟨k, z, hk, hz⟩ := h hij
  obtain ⟨a, ha⟩ := he k ⟨z, hk.symm⟩
  rw [hk] at ha
  exact hz ((coord_eigenvalue ha hi).trans (coord_eigenvalue ha hj).symm)

end BMSZ.Counting.Symmetric.Marked.Frame
