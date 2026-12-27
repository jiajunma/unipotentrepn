import CombUnipotent.Cartans.RealMatrixOrderedFlag

/-! # The top wedge of the natural signed weight basis on the prescribed space -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.TypeDModel
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module FormData Change Regular Lines
open CartanB.Langlands (Axis N)
open CartanD.Langlands
variable {t s r n : ℕ} {A B G : Type}

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V} {H K : Subgroup (V ≃ₗ[ℂ] V)} [DecidableEq A] [Fintype A]

abbrev Place (C : ClassicalSpace V) (H : Subgroup (V ≃ₗ[ℂ] V)) (t s r : ℕ)
    (A : Type) [Fintype A] :=
  Position C H (paired t s r A) (torus t s r A)

open BMSZ.Orbit.Orientation (anti top flag_unit wedge_iff)

variable (a : Place C H t s r A) (o : Axis t s r A ≃ Fin n) (q : SignedPerm (Merged t s r A))

def flag (i : Fin (2*n)) : V := a.P.map.symm (letter (lines o q i))

theorem flag_map (i : Fin (2*n)) : a.P.map (flag a o q i) = letter (lines o q i) :=
  a.P.map.apply_symm_apply _

theorem flag_gram : BMSZ.Orbit.Orientation.gram C (flag a o q) = anti (2*n) := by
  ext i j
  change C.B (flag a o q i) (flag a o q j) = if i.rev = j then 1 else 0
  rw [← a.P.B,flag_map,flag_map]
  change (paired t s r A).B _ _ = _
  rw [B_letter,letter_apply]
  change 1 * (if Paired.swap _ (lines o q i) = lines o q j then 1 else 0) = _
  simp only [← reverse_line,one_mul,(lines o q).injective.eq_iff]

theorem flag_normalized : top (BMSZ.Orbit.Orientation.gram C (flag a o q)) = 1 := by
  rw [flag_gram,flag_unit]

def compatible (b : Basis (Fin (2*n)) ℂ V) : Prop :=
  ∀ F : V [⋀^Fin (2*n)]→ₗ[ℂ] ℂ, F (flag a o q) = F b

theorem compatible_iff (b : Basis (Fin (2*n)) ℂ V) :
    compatible a o q b ↔ b.det (flag a o q) = 1 := wedge_iff b _

theorem flag_move {f : V ≃ₗ[ℂ] V} (hf : f ∈ C.compactGroup) :
    flag (a.move hf) o q = f.toLinearMap ∘ flag a o q := rfl

end BMSZ.Counting.RealMatrix.TypeDModel
