import CombUnipotent.Cartans.RealMatrixQWedge

/-! # Signed hyperbolic flags and the top pairing in all ranks -/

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

open TypeDModel (slots reverse)
open Orbit.Orientation (basis_of_unit gram_change)

variable (o : X t k ≃ Fin n) (q : SignedPerm (X t k))

theorem flag_gram : gram C (flag p o q) = anti (2*n) := by
  ext i j
  change C.B (flag p o q i) (flag p o q j) = if i.rev = j then 1 else 0
  obtain ⟨u,rfl⟩ := (slots o).surjective i
  obtain ⟨v,rfl⟩ := (slots o).surjective j
  simp only [flag,Function.comp_apply,Equiv.symm_apply_apply,polar_gram,← onLines_paired q u,
    (onLines q).injective.eq_iff,← reverse,(slots o).injective.eq_iff]

theorem flag_normalized : top (gram C (flag p o q)) = 1 := by
  rw [flag_gram,flag_unit]

theorem basis : ∃ b : Basis (Fin (2*n)) ℂ V, ⇑b = flag p o q :=
  basis_of_unit (((Pi.basisFun ℂ _).map p.P.map.symm).reindex (slots o))
    (flag_normalized p o q)

theorem normalized : top (gram C (interlaced C (initial p ∘ o.symm))) = 1 := by
  obtain ⟨b,hb⟩ := basis p o 1
  rw [gram_change C b,wedge,← hb,b.det_self,one_mul,mul_one,hb,flag_normalized]

theorem sign (F : V [⋀^Fin (2*n)]→ₗ[ℂ] ℂ) :
    F (flag p o q) = parity q * F (flag p o 1) := by
  let w := (slots o).permCongr (onLines q)
  have hs : ((Perm.sign w).val : ℂ) = parity q := by
    rw [Perm.sign_permCongr,sign_onLines]
  have he : flag p o q = flag p o 1 ∘ w := by
    funext i
    simp [flag,w]
  rw [he,F.map_perm,← hs]
  change (Perm.sign w).val • F (flag p o 1) = _
  rw [zsmul_eq_mul]

end BMSZ.Counting.RealMatrix.QuaternionOrientation
