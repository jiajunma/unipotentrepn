import CombUnipotent.Cartans.RealMatrixQGram

/-! # The geometric orientation test for every signed chart of type D* -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.QuaternionOrientation
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module FormData Lines Sum Standard
open Orbit.Orientation (top gram anti flag_unit)
variable {n : ℕ}

variable {t k : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {H : Subgroup (V ≃ₗ[ℂ] V)} (p : Standard.Position C H (Chart.quatOrth t k))

variable (o : X t k ≃ Fin n) (q : SignedPerm (X t k))

/-- The flag in (6.7) has the preferred top wedge of (6.5). -/
def Compatible : Prop :=
  ∀ u : Fin n → V, top (gram C (interlaced C u)) = 1 →
    ∀ F : V [⋀^Fin (2*n)]→ₗ[ℂ] ℂ, F (flag p o q) = F (interlaced C u)

theorem preferred [FiniteDimensional ℂ V] (u : Fin n → V)
    (h : top (gram C (interlaced C u)) = 1) (F : V [⋀^Fin (2*n)]→ₗ[ℂ] ℂ) :
    F (flag p o q) = parity q * F (interlaced C u) := by
  have hJ : C.ε * C.d = -1 := by rw [p.he,p.hd]; exact one_mul _
  obtain ⟨b,hb⟩ := basis p o 1
  rw [sign,← wedge p o]
  exact congrArg (parity q * ·) (unique hJ b h (normalized p o) F)

theorem compatible_iff [FiniteDimensional ℂ V] : Compatible p o q ↔ parity q = 1 := by
  constructor
  · intro h
    obtain ⟨b,hb⟩ := basis p o 1
    have he := h _ (normalized p o) b.det
    rwa [sign,wedge,← hb,b.det_self,mul_one] at he
  · intro h u hu F
    rw [preferred p o q u hu,h,one_mul]

theorem standard [FiniteDimensional ℂ V] : Compatible p o 1 :=
  (compatible_iff p o _).mpr (map_one _)

end BMSZ.Counting.RealMatrix.QuaternionOrientation
