import CombUnipotent.Cartans.RealMatrixSpQuatWeyl

/-! # Exact quaternionic normalizer images in the coordinates used in counting -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Standard
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module FormData
variable {I : Type}

open Lines Sum
variable {t s r : ℕ} {A : Type}

namespace Q
open Roots
variable {k : ℕ}

theorem c_image (e : Perm (LinesOf t s r (Fin 0))) :
    Allowed (Chart.quatSympl t s r).data e ↔ ∃! g, onLines (realizeC g) = e := by
  rw [Chart.full_image _ _ rfl]
  constructor
  · rintro ⟨⟨g,c,u⟩,rfl,_⟩
    rw [Chart.empty_one u]
    have he : onLines (realizeC (g,c)) = onLines (normalMap t s r (Fin 0) (g,c,1)) := by
      rw [c_map]
    exact ⟨(g,c),he,fun _ h ↦ c_injective (onLines_injective (h.trans he.symm))⟩
  · rintro ⟨g,rfl,_⟩
    rw [c_map]
    exact ⟨_,rfl,fun _ h ↦ normalMap_injective (onLines_injective h)⟩

theorem d_image (e : Perm (LinesOf t k 0 (Fin 0))) :
    Allowed (Chart.quatOrth t k).data e ↔ ∃! g, onLines (realizeD g) = e := by
  rw [Chart.symplectic_image _ rfl]
  constructor
  · rintro ⟨⟨⟨g,u⟩,v⟩,rfl,_⟩
    rw [Chart.empty_one u]
    have he : onLines (realizeD (g,v)) =
        onLines (CartanSp.includeNormal (A := Fin 0) ((g,1),v)) := by
      rw [d_map]
    exact ⟨(g,v),he,fun _ h ↦ d_injective (onLines_injective (h.trans he.symm))⟩
  · rintro ⟨g,rfl,_⟩
    rw [d_map]
    exact ⟨_,rfl,fun _ h ↦ CartanSp.includeNormal_injective (onLines_injective h)⟩

end Q

end BMSZ.Counting.RealMatrix.Standard
