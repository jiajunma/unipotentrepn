import CombUnipotent.Theory.JAMSFullKernel
import CombUnipotent.Theory.JAMSLinearRows
import CombUnipotent.Theory.TypeAPacketDuflo

/-! # The full character and maximal annihilator on every nonzero module -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Analysis
open scoped ComplexConjugate Matrix.Norms.Operator
open BMSZ.Orbit BMSZ.Counting.ComplexGroups
open BMSZ.Analysis.SectionTen.InductionStep

theorem linear_killed_iff {n : ℕ} {l : List ℤ} (hl : l.length = n) {V : Type} [AddCommGroup V]
    [Module ℂ V] [Nontrivial V] (d : Family.linear.U n →ₐ[ℂ] Module.End ℂ V) :
    Killed l d ↔ Annihilator.ideal d = TypeAPacket.maximal (duflo Family.linear n) (linearChar n
      l) := by
  exact killed_iff (f := Family.linear) (l := l) (linearChar n l)
    (Set.ext (fun u => linear_kernel_iff hl u)) d

theorem linear_annihilator_iff {n : ℕ} {l : List ℤ} (hl : l.length = n) {V : Type} [AddCommGroup V]
    [Module ℂ V] [Nontrivial V] (d : Family.linear.U n →ₐ[ℂ] Module.End ℂ V) :
    Killed l d ↔ Infinitesimal d (Subalgebra.center ℂ (Family.linear.U n)).val (linearChar n l)
      ∧ IsCoatom (Annihilator.ideal d) := by
  exact Iff.trans
    (killed_iff (f := Family.linear) (l := l) (linearChar n l)
      (Set.ext (fun u => linear_kernel_iff hl u)) d)
    (TypeAPacket.annihilator_iff (duflo Family.linear n) (linearChar n l) d)

theorem linear_killed_vectors {n : ℕ} {l : List ℤ} (hl : l.length = n) {V : Type} [AddCommGroup V]
    [Module ℂ V] [Nontrivial V] (d : Family.linear.U n →ₐ[ℂ] Module.End ℂ V) :
    Killed l d ↔ ∀ r ∈ TypeAPacket.maximal (duflo Family.linear n) (linearChar n l), ∀ v, d r v
      = 0 := by
  exact (killed_iff (f := Family.linear) (l := l) (linearChar n l)
    (Set.ext (fun u => linear_kernel_iff hl u)) d).trans
    (TypeAPacket.kernel_iff (duflo Family.linear n) (linearChar n l) d).symm

end BMSZ.Theory.Paper.JAMS.Family
