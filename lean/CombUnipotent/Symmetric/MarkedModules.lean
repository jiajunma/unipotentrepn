import CombUnipotent.Symmetric.MarkedFactors
import CombUnipotent.Symmetric.Coherent

/-!
# From the marked orbit sum to the four induced modules

The finite orbit sum is an actual representation. Applying the same computation
to coherent continuation still requires identifying its character with that sum.
-/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open Representation JInduction
open scoped Classical

variable {n : ℕ} (U : Marked n → Prop) (u : Bool)

def summand (x : Marked n) := ind x.stab.subtype (characterLine (x.imSign u))

def orbitRep := directSum (fun c : Classes U ↦ summand u c.out.val)

theorem orbitRep_standard : (table U u).Standard (orbitRep U u) := by
  let : Fintype (Classes U) := (table U u).index
  exact char_sum (fun c : Classes U ↦ summand u c.out.val)

variable {U u} {T : Cartans n} (d : Charts (table U u) T)
  {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (ρ : Representation ℂ (S n) V)

include d in
theorem standard_iff : (table U u).Standard ρ ↔ Nonempty (ρ.Equiv T.rep) := by
  refine ⟨d.iso, fun h g ↦ ?_⟩
  rw [CrossAction.char_iff.mpr h, ← CrossAction.char_iff.mpr (d.iso (orbitRep_standard U u))]
  exact orbitRep_standard U u g

/-- A marked character formula supplies the complete factor for the KLV comparison. -/
def factor {A : FDRep ℂ (S n)} (h : (table U u).Standard (realize A)) : Factor A T :=
  ⟨table U u, h, d⟩

theorem real_iso (n : ℕ) :
    Nonempty ((orbitRep (n := n) unrestricted false).Equiv (Cartans.real n).rep) :=
  (realCharts n).iso (orbitRep_standard _ _)

theorem quaternionic_iso (t : ℕ) :
    Nonempty ((orbitRep (n := 2 * t) perfect false).Equiv (Cartans.paired t true).rep) :=
  (pairedCharts t false).iso (orbitRep_standard _ _)

theorem bad_unitary_iso (t : ℕ) :
    Nonempty ((orbitRep (n := 2 * t) perfect true).Equiv (Cartans.paired t false).rep) :=
  (pairedCharts t true).iso (orbitRep_standard _ _)

theorem good_unitary_iso (n : ℕ) (pq : Orbit.Signs) :
    Nonempty ((orbitRep (n := n) (atSignature pq) true).Equiv (Cartans.unitary n pq).rep) :=
  (unitaryCharts n pq).iso (orbitRep_standard _ _)

end BMSZ.Counting.Symmetric.Marked
