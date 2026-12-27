import CombUnipotent.Cartans.RealMatrixSpQuaternionic
import CombUnipotent.Cartans.QuatSigns

/-! # The two quaternionic normalizer maps after the signed change of coordinates -/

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

abbrev Compact (s r : ℕ) := CartanQ.CompactC s r
abbrev QC (t s r : ℕ) := Paired.H (Fin t) × Compact s r
abbrev QD (t k : ℕ) := Paired.H (Fin t) × Perm (Fin k)

def realizeC (g : QC t s r) : SignedPerm (Axes t s r (Fin 0)) :=
  embed t (Equiv.refl _) (CartanQ.realMap _ blocks g)

def realizeD (g : QD t k) : SignedPerm (Axes t k 0 (Fin 0)) :=
  embed t (only k) (CartanQ.realMap _ permute g)

theorem c_map (g : QC t s r) :
    realizeC g = normalMap t s r (Fin 0) (g.1,g.2,1) := by
  change embed t _ (blocks ((reorder _ g.1).val,blocks g.2)) = _
  rw [relabel]
  have he : rename (Equiv.refl _) (blocks g.2) = blocks g.2 :=
    SignedPerm.ext (Equiv.ext fun _ ↦ rfl) rfl
  rw [he]
  rfl

theorem only_map (g : Perm (Fin k)) :
    rename (only k) (permute g) = blocks (permute g,1) := by
  refine SignedPerm.ext (Equiv.ext ?_) (funext ?_) <;> rintro (i|i) <;>
    first | rfl | exact i.elim0

theorem d_map (g : QD t k) :
    realizeD g =
      CartanSp.includeNormal (A := Fin 0) ((g.1,1),g.2) := by
  change embed t _ (blocks ((reorder _ g.1).val,permute g.2)) = _
  rw [relabel,only_map]
  rfl

theorem c_injective : Function.Injective (realizeC (t := t) (s := s) (r := r)) :=
  (embed _ _).injective.comp (CartanQ.real_inj _ blocks_injective)

theorem d_injective : Function.Injective (realizeD (t := t) (k := k)) :=
  (embed _ _).injective.comp (CartanQ.real_inj _ (fun _ _ h ↦ congrArg SignedPerm.π h))

end Q

end BMSZ.Counting.RealMatrix.Standard
