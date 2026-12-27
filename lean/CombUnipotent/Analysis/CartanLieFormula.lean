import CombUnipotent.Analysis.CartanLieCountForms

/-!
# Cartan integration on the native matrix groups of all six kinds

Only the grading signature and the two structural signs are needed
to match the Lie algebra to the root table. The basis is constructed
for every regular splitting of the defining weights.
-/

noncomputable section
namespace BMSZ.Analysis.Polar.Lie
open ClassicalSpace RootDensity
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V}

variable {R : Signature} {H : Seed C R} {χ : Coord R.rank → ℝ}
  {A : Module.End ℂ V}

open MeasureTheory

theorem orthogonal (R : Signature) (h : R.kind = .B ∨ R.kind = .D) :
    Matched (ClassicalSpace.orthogonal R.p R.q) R := by
  refine ⟨(R.fits_orthogonal h).signature,?_,?_⟩
  · change (1:ℂ) = _
    rcases h with h|h <;> simp [sign,diagonal,h]
  · change (1:ℂ) = _
    rcases h with h|h <;> simp [grading,h]

theorem symplectic (R : Signature) (h : R.kind = .C ∨ R.kind = .M) :
    Matched (ClassicalSpace.symplectic R.p) R := by
  refine ⟨(R.fits_symplectic h).signature,?_,?_⟩
  · change (-1:ℂ) = _
    rcases h with h|h <;> simp [sign,diagonal,h]
  · change (-1:ℂ) = _
    rcases h with h|h <;> simp [grading,h]

theorem quaternionicSymplectic (R : Signature) (h : R.kind = .Cstar) :
    Matched (ClassicalSpace.quaternionicSymplectic (R.p/2) (R.q/2)) R := by
  refine ⟨(R.fits_Cstar h).signature,?_,?_⟩
  · change (-1:ℂ) = _
    simp [sign,diagonal,h]
  · change (1:ℂ) = _
    simp [grading,h]

theorem quaternionicOrthogonal (R : Signature) (h : R.kind = .Dstar) :
    Matched (ClassicalSpace.quaternionicOrthogonal R.p) R := by
  refine ⟨(R.fits_Dstar h).signature,?_,?_⟩
  · change (1:ℂ) = _
    simp [sign,diagonal,h]
  · change (-1:ℂ) = _
    simp [grading,h]

namespace Matched
variable [FiniteDimensional ℂ V] (h : Matched C R)
  {G : Type*} [Group G] [TopologicalSpace G] (M : C.MatrixModel G) (hn : M.Native)

def seed : Seed C R := Regular.commonAxis h.fits h.copies

def basis (H : Seed C R) : Basis H (Module.finrank ℝ (central H)) :=
  (positive H h).complete h.small

variable [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

def formula (dg : Measure G) [dg.IsHaarMeasure] :
    Symplectic.Formula R (M.coord R h.fits) dg :=
  (h.basis h.seed).haar M hn h.fits dg

def cover {D : Type*} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    [MeasurableSpace D] [BorelSpace D]
    (π : D →* G) (hc : Continuous π) (ho : IsOpenMap π) (hs : Function.Surjective π)
    (hk : IsCompact (π.ker : Set D)) (dd : Measure D) [dd.IsHaarMeasure] :
    Symplectic.Formula R (M.coord R h.fits ∘ π) dd :=
  cover_haar π hc ho hs hk dd (hn.continuous_coord _ _).measurable (h.formula M hn)

end Matched
end BMSZ.Analysis.Polar.Lie
