import CombUnipotent.Cartans.RealMatrixPacketReflections

/-! # The packet criterion on a single regular block of the adjoint coset -/

noncomputable section

namespace BMSZ.Theory.Packet
open scoped Classical ComplexConjugate Real

open Counting Counting.Cartans Counting.RealMatrix Orbit
variable (P : Packet)

open JInduction RealTorus.Coherent RealTorus.Coherent.System Module

variable {P} {V : Type} [AddCommGroup V] [Module ℂ V]
  {Z : System P.adjointLattice V} {a : Signed.Lattice P}
  (D : Z.Invariant (Signed.rootAction (Signed.coordinates P) a))
  (e : (realize P.whole).Equiv (continuation D))
  (r : P.matrixTable.C → ℕ) (ν : P.adjointLattice)
  (hν : Function.Bijective (Z.evaluation ν))

/-- All terms in this test lie in the same infinitesimal character block. -/
def RootComparison (B : Basis P.matrixTable.Space ℂ (Z.block ν)) :=
  ∀ g ∈ P.reflections, P.matrixTable.IntegralStep (atBlock D ν hν) B r g

include e in
theorem standard_iff_root_comparison :
    P.matrixCartans.Standard ↔ ∃ B, RootComparison D r ν hν B :=
  standard_iff_reflections (e.trans (evaluationEquiv D ν hν)) r

include e in
theorem reduce_on_root_block (ht : P.Translation) (hf : P.Filtration)
    (ho : P.FamilyOrder) (hv : P.WeakDuals) (hg : P.GeometricCut)
    (B : Basis P.matrixTable.Space ℂ (Z.block ν))
    (hs : RootComparison D r ν hν B) :
    Nat.card P.U = count P.xs P.s P.z P.i :=
  reduce_on_reflections (e.trans (evaluationEquiv D ν hν)) r ht hf ho hv hg B hs

include e in
theorem standard_iff_regular_comparison
    (h : ∀ μ, Signed.IsRegular (a+μ.val) → Function.Bijective (Z.evaluation μ)) :
    P.matrixCartans.Standard ↔ ∃ (μ : P.adjointLattice) (hμ : Signed.IsRegular (a+μ.val)),
      ∃ B, RootComparison D r μ (h μ hμ) B := by
  constructor
  · intro hs
    obtain ⟨μ,hμ⟩ := Signed.common_regular a
    exact ⟨μ,hμ,(standard_iff_root_comparison D e r μ (h μ hμ)).mp hs⟩
  · rintro ⟨μ,hμ,hB⟩
    exact (standard_iff_root_comparison D e r μ (h μ hμ)).mpr hB

end BMSZ.Theory.Packet
