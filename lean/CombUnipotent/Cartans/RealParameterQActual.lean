import CombUnipotent.Cartans.RealParameterQRoots
import CombUnipotent.Cartans.RealMatrixSpQuotient

/-! # The quaternionic shifts and the actual normalizer maps -/

noncomputable section

namespace BMSZ.Counting.CartanQ.Langlands
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open CartanB RealTorus Sum
variable {t s r : ℕ}

open RealMatrix Standard Imaginary
open CartanB.Langlands.Chamber (Plane plane direction paired two)
variable {n : ℕ} (o : I t s r ≃ Fin n) (q : SignedPerm (I t s r))
  (B : Chart t s r (Fin 0))

def fromSpace (axial : Bool) (o : I t s r ≃ Fin n) (B : Chart t s r (Fin 0)) : Roots t s r :=
  fun f ↦ { Chamber.roots axial o f with
    compactPair := pairSum o f B
    compact := compactSum o f B axial }

theorem fromSpace_C :
    fromSpace true o (Chart.quatSympl t s r) = Chamber.roots true o := by
  funext f
  rw [fromSpace,funext (pairSum_eq o f _ (by norm_num [Chart.quatSympl,Signs.qsp])),
    funext (compact_C o f)]
  rfl

variable (p : I t s 0 ≃ Fin n)

theorem fromSpace_D :
    fromSpace false p (Chart.quatOrth t s) = Chamber.roots false p := by
  funext f
  rw [fromSpace,funext (pairSum_eq p f _ (by norm_num [Chart.quatOrth,Signs.qso])),
    funext (compact_D p f)]
  rfl

theorem covariant_C (g : Q.QC t s r) :
    Covariant true (fromSpace true o (Chart.quatSympl t s r))
      ((FiniteWeyl.qsp t s r).incl g) := by
  rw [fromSpace_C]
  change Covariant true _ (Q.realizeC _)
  rw [Q.c_map]
  exact Chamber.covariant_C o (((g.1,1),g.2.1),g.2.2)

theorem covariant_D (g : Q.QD t s) :
    Covariant false (fromSpace false p (Chart.quatOrth t s)) ((FiniteWeyl.qso t s).incl g) := by
  rw [fromSpace_D]
  change Covariant false _ (Q.realizeD _)
  rw [Q.d_map]
  exact Chamber.covariant_D p _

end BMSZ.Counting.CartanQ.Langlands
