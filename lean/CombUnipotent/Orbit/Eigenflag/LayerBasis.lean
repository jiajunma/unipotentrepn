import CombUnipotent.Orbit.Eigenflag.SectionBasis
import CombUnipotent.Orbit.Eigenflag.ExtensionBasis
import CombUnipotent.Orbit.Eigenflag.InclusionQuotientExact

/-! # Bases from the actual successive quotients -/

noncomputable section
namespace BMSZ.Orbit.Eigenflag
open Module
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Split at one step by lifting the basis of its quotient. -/
theorem layer_basis {U W : Submodule R M} (h : U ≤ W) {m n : ℕ}
    (a : Basis (Fin m) R U) (b : Basis (Fin n) R (W ⧸ U.comap W.subtype)) :
    Nonempty (Basis (Fin (m+n)) R W) := by
  let T := U.comap W.subtype
  choose v hv using fun i ↦ T.mkQ_surjective (b i)
  obtain ⟨B⟩ := extension_basis (Submodule.inclusion h) T.mkQ (inclusion_quotient_exact h)
    (Submodule.inclusion_injective h) _ (section_basis T.mkQ b v hv) a b
  exact ⟨B.reindex finSumFinEquiv⟩

/-- Sum the ranks before taking any fibre. The tail is zero, and a
zero successive quotient contributes an empty set of basis indices. -/
theorem filtered_basis (F : ℕ → Submodule R M) (d : ℕ → ℕ) (n : ℕ)
    (h : ∀ i < n, F (i+1) ≤ F i) (hz : F n = ⊥)
    (b : ∀ i < n, Nonempty (Basis (Fin (d i)) R (F i ⧸ (F (i+1)).comap (F i).subtype))) :
    Nonempty (Basis (Fin (∑ i ∈ Finset.range n, d i)) R (F 0)) := by
  induction n generalizing F d with
  | zero =>
    rw [hz,Finset.range_zero,Finset.sum_empty]
    exact ⟨Basis.empty _⟩
  | succ n ih =>
    obtain ⟨a⟩ := ih (fun i ↦ F (i+1)) (fun i ↦ d (i+1))
      (fun i hi ↦ h (i+1) (Nat.succ_lt_succ hi)) hz
      (fun i hi ↦ b (i+1) (Nat.succ_lt_succ hi))
    obtain ⟨b₀⟩ := b 0 (Nat.zero_lt_succ n)
    rw [Finset.sum_range_succ']
    exact layer_basis (h 0 (Nat.zero_lt_succ n)) a b₀

end BMSZ.Orbit.Eigenflag
