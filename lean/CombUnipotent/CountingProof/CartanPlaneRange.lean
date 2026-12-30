import CombUnipotent.CountingProof.CartanPlaneBasic

/-! # Fixed vectors and split half-planes in Counting 6.10 -/

noncomputable section
namespace BMSZ.Counting.Standard.CartanPlane
open BMSZ BMSZ.Analysis BMSZ.Orbit BMSZ.Counting BMSZ.Counting.Standard
open BMSZ.Counting.Roots Module DualPart
open scoped Classical Pointwise

theorem compression_iff {V : Type*} [AddCommGroup V] [Module ℂ V]
    {P : V →ₗ[ℂ] V} (hp : IsIdempotentElem P) (T : V → V) :
  (∀ x, P (T (P x)) = T (P x)) ↔ ∀ x ∈ LinearMap.range P, T x ∈ LinearMap.range P := by
  constructor
  · rintro h _ ⟨x, rfl⟩
    exact ⟨T (P x), h x⟩
  · intro h x
    obtain ⟨y, hy⟩ := h (P x) ⟨x, rfl⟩
    rw [← hy]
    exact LinearMap.congr_fun (show P.comp P = P from hp) y

theorem half_space {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {s : Kind} (A : ClassicalData s V) {k : ℕ} (hd : finrank ℂ V = 2 * k) :
  (∃ X : Submodule ℂ V, Isotropic A.space X ∧ finrank ℂ X = k) ↔
        SplitTest (.classical s) A := by
  refine Iff.trans ?_ (Standard.split_iff_test (V := V) (.classical s) A)
  change _ ↔ A.toFormSpace.Split
  rw [A.toFormSpace.split_iff_plane]
  constructor
  · rintro ⟨X, hX, hk⟩
    exact ⟨X, hX.real, hX.null, by omega⟩
  · rintro ⟨X, hJ, hB, hk⟩
    exact ⟨X, ⟨hJ, hB⟩, by omega⟩

end BMSZ.Counting.Standard.CartanPlane
