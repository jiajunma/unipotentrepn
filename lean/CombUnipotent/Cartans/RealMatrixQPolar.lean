import CombUnipotent.Cartans.RealMatrixQPreferred
import CombUnipotent.Cartans.RealMatrixOrderedParity

/-! # The actual hyperbolic basis in the difference coordinates of type D* -/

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

abbrev X (t k : ℕ) := Axes t k 0 (Fin 0)
abbrev Y (t k : ℕ) := LinesOf t k 0 (Fin 0)

def turn (t k : ℕ) : SignedPerm (X t k) :=
  Roots.blocks (alternate (Fin t),1)

def polar (i : Y t k) : V := (if i.2 then (-1:ℂ) else 1) • p.P.map.symm (letter (onLines (turn t k) i))

theorem polar_map (i : Y t k) :
    p.P.map (polar p i) = (if i.2 then (-1:ℂ) else 1) • letter (onLines (turn t k) i) := by
  rw [polar,map_smul,LinearEquiv.apply_symm_apply]

theorem polar_gram (i j : Y t k) :
    C.B (polar p i) (polar p j) = if Paired.swap _ i = j then 1 else 0 := by
  rw [← p.P.B,polar_map,polar_map,LinearMap.BilinForm.smul_left,LinearMap.BilinForm.smul_right]
  let D := (Chart.quatOrth t k).data
  change _ * (_ * D.B _ _) = _
  rw [D.B_letter,letter_apply]
  have hk (i : Y t k) : D.k i = 1 := by
    simp [D,Chart.quatOrth,Signs.model,Signs.k,Signs.qso]
  have hd : D.d = -1 := rfl
  rw [hk,hd]
  have hp : D.pair (onLines (turn t k) i) = onLines (turn t k) (Paired.swap _ i) :=
    (onLines_paired (turn t k) i).symm
  simp only [hp,(onLines (turn t k)).injective.eq_iff]
  by_cases h : Paired.swap _ i = j
  · subst j
    rcases i with ⟨i,_|_⟩ <;> simp
  · simp [h]

end BMSZ.Counting.RealMatrix.QuaternionOrientation
