import CombUnipotent.Cartans.RealMatrixPacketRegularBlock
import CombUnipotent.Cartans.RealParameterSimplePair

/-! # The local test on adjacent and terminal simple reflections -/

noncomputable section

namespace BMSZ.Theory.Packet
open scoped Classical ComplexConjugate Real

open Counting Counting.Cartans Counting.RealMatrix Orbit
variable (P : Packet)

open JInduction RealTorus.Coherent RealTorus.Coherent.System Module CartanSp

variable {b c : ℕ} (e : Fin b ≃ AxisB P.xs P.s) (f : Fin c ≃ AxisG P.xs P.s)

def simpleRoots := Signed.simple (Signed.coordinates P) e f

theorem simple_generate : Subgroup.closure (P.simpleRoots e f) = ⊤ :=
  Signed.simple_generate _ _ _

theorem simple_reflections : P.simpleRoots e f ⊆ P.reflections :=
  Signed.simple_integral _ _ _

variable {P} {V : Type} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ P.G V} (u : (realize P.whole).Equiv ρ)
  (r : P.matrixTable.C → ℕ)

include u in
theorem standard_iff_simple :
    P.matrixCartans.Standard ↔ ∃ B : Basis P.matrixTable.Space ℂ V,
      ∀ g ∈ P.simpleRoots e f, P.matrixTable.IntegralStep ρ B r g := by
  rw [standard_iff_reflections u r]
  constructor
  · rintro ⟨B,hB⟩
    exact ⟨B,fun g hg ↦ hB g (P.simple_reflections e f hg)⟩
  · rintro ⟨B,hB⟩
    let _ : Finite P.G := Finite.of_injective P.matrixTable.incl P.matrixTable.inj
    exact ⟨B,fun g _ ↦ P.matrixTable.integral_generated ρ B r (P.simple_generate e f) hB g⟩

variable {Z : System P.adjointLattice V} {a : Signed.Lattice P}
  (D : Z.Invariant (Signed.rootAction (Signed.coordinates P) a))
  (v : (realize P.whole).Equiv (continuation D))
  (ν : P.adjointLattice) (hν : Function.Bijective (Z.evaluation ν))

include v in
theorem reduce_on_simple (ht : P.Translation) (hf : P.Filtration)
    (ho : P.FamilyOrder) (hv : P.WeakDuals) (hg : P.GeometricCut)
    (B : Basis P.matrixTable.Space ℂ (Z.block ν))
    (hs : ∀ g ∈ P.simpleRoots e f, P.matrixTable.IntegralStep (atBlock D ν hν) B r g) :
    Nat.card P.U = count P.xs P.s P.z P.i :=
  reduce_with_matrices ht hf ho hv hg
    ((standard_iff_simple e f (v.trans (evaluationEquiv D ν hν)) r).mpr ⟨B,hs⟩)

end BMSZ.Theory.Packet
