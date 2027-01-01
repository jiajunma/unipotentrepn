import CombUnipotent.LeviExtension.SliceLocus
import CombUnipotent.LeviExtension.SlicePath

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Eigenflag BMSZ.Analysis.SectionTen.Moment
open scoped Classical
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {C : ClassicalSpace V} {T : End ℂ V} {ys : DualPart}
    {ι α : Type} [Finite ι] [Finite α]
    {b : (C.g × ℂ) ≃ₗ[ℂ] (ι → ℂ)}
    {a c : ι → TrivSqZeroExt ℂ ℂ}
    {p : C.g × ℂ →ₗ[ℂ] ↥(orbit_directions C T ⊓ C.p)}
    {w : ↥(orbit_directions C T ⊓ C.p) ≃ₗ[ℂ] (α → ℂ)}
    {W : α → MvPolynomial ι ℂ}
    {d : ↥(orbit_directions C T ⊓ C.p) →ₗ[ℂ] End ℂ V}
    {j : End ℂ V →ₗ[ℂ] (C.g × ℂ)}
    {u : α → TrivSqZeroExt ℂ ℂ}

/-- Centered coordinates recover the signed point in the ambient space. -/
theorem slice_translate (ht : T ∈ C.p)
    (hj : ∀ z : C.g, j z.val = (z, 0))
    (A : End ℂ V) (hA : A ∈ C.p) :
    T + (j (A - T)).1.val = A ∧ (j (A - T)).2 = 0 := by
  have h : j (A - T) = ((⟨A - T, C.g.sub_mem hA.1 ht.1⟩ : C.g), (0 : ℂ)) :=
    hj (⟨A - T, C.g.sub_mem hA.1 ht.1⟩ : C.g)
  rw [h]
  constructor
  · change T + (A - T) = A
    rw [add_comm T (A - T), sub_add_cancel]
  · rfl

end BMSZ.Theory.LeviExtension.Effective
