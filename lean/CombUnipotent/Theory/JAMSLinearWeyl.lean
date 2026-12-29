import CombUnipotent.Theory.JAMSCharacterOrbits
import CombUnipotent.Theory.JAMSVermaMap

/-! # The precise permutation criterion, with repeated entries and zero rank -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Counting.Symmetric.Marked.Cartan Module
open BMSZ.Counting.Symmetric.Marked BMSZ.Counting.Continuation.AV

theorem linearChar_eq_iff (n : ℕ) (l k : List ℤ) :
    linearChar n l = linearChar n k ↔ ∃ g : Equiv.Perm (Fin n), ∀ i : Fin n, l.getD (g i).val 0
      = k.getD i.val 0 := by
  let B := Pi.basisFun ℂ (Fin n)
  change basisChar B l = basisChar B k ↔ _
  rw [basisChar_eq, flagChar_orbit, weyl_orbit_iff_arrange]
  constructor
  · rintro ⟨g, h⟩
    refine ⟨g.symm, fun i => ?_⟩
    exact congrFun ((halfWeight_injective B) h) i
  · rintro ⟨g, h⟩
    refine ⟨g.symm, ?_⟩
    apply congrArg (halfWeight B (Equiv.refl _))
    funext i
    exact h i

theorem flagChar_reorder {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (B : Basis (Fin n) ℂ V) {l k : List ℤ} (g : Equiv.Perm (Fin n)) (h : ∀ i : Fin n, l.getD (g
    i).val 0 = k.getD i.val 0) :
    flagChar B l = flagChar B k := by
  rw [flagChar_orbit, weyl_orbit_iff_arrange]
  refine ⟨g.symm, ?_⟩
  have he : arrange g.symm.symm (listEntry l) = listEntry k := funext h
  exact congrArg (halfWeight B (Equiv.refl _)) he

end BMSZ.Theory.Paper.JAMS.Family
