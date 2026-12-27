import CombUnipotent.Cartans.RealMatrixPacketSchreierWords

/-! # Counting from continuation on generators and the imaginary signs -/

noncomputable section

namespace BMSZ.Theory.Packet
open scoped Classical ComplexConjugate Real

open Counting Counting.Cartans Counting.RealMatrix Orbit
variable (P : Packet)

open JInduction Module
variable {P} {U : Type} [AddCommGroup U] [Module ℂ U]
  (σ : Representation ℂ P.matrixTable.ambient U)
  (e : (realize P.whole).Equiv (σ.comp P.matrixTable.incl))
  (b : Basis P.matrixTable.Space ℂ U) (r : P.matrixTable.C → ℕ)

include e

theorem standard_of_generators (D : P.matrixTable.GeneratorRules σ b r) :
    P.matrixCartans.Standard :=
  P.matrixTable.standard_of_decomposition (realize P.whole) σ e D.decomposition

theorem standard_of_words (D : P.matrixTable.WordRules σ b r) :
    P.matrixCartans.Standard :=
  standard_of_generators σ e b r D.generators

theorem standard_of_schreier {S : Set P.matrixTable.ambient} (hS : Subgroup.closure S = ⊤)
    (hl : ∀ g ∈ S, P.matrixTable.TriangularAt σ b r g)
    (hs : P.matrixTable.SchreierSigns σ b S) : P.matrixCartans.Standard :=
  standard_of_words σ e b r (P.matrixTable.wordRules σ b r hS hl hs)

theorem reduce_with_generators (ht : P.Translation) (hf : P.Filtration)
    (ho : P.FamilyOrder) (hv : P.WeakDuals) (hg : P.GeometricCut)
    (D : P.matrixTable.GeneratorRules σ b r) :
    Nat.card P.U = count P.xs P.s P.z P.i :=
  reduce_with_matrices ht hf ho hv hg (standard_of_generators σ e b r D)

theorem reduce_with_schreier (ht : P.Translation) (hf : P.Filtration)
    (ho : P.FamilyOrder) (hv : P.WeakDuals) (hg : P.GeometricCut)
    {S : Set P.matrixTable.ambient} (hS : Subgroup.closure S = ⊤)
    (hl : ∀ g ∈ S, P.matrixTable.TriangularAt σ b r g)
    (hs : P.matrixTable.SchreierSigns σ b S) :
    Nat.card P.U = count P.xs P.s P.z P.i :=
  reduce_with_matrices ht hf ho hv hg (standard_of_schreier σ e b r hS hl hs)

end BMSZ.Theory.Packet
