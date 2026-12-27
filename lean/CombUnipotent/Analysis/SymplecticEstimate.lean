import CombUnipotent.Analysis.SymplecticCover
import CombUnipotent.Analysis.SymplecticSigned
import CombUnipotent.Analysis.HeisenbergCompact

/-!
# Lemma 6.8 for the classical matrix models

The input involves the oscillator representations and their covariance on the
finite-dimensional Heisenberg group. The proof constructs the parameters,
the joint coefficient chart and both continuous seminorms.
-/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open Module Real Weights
open scoped InnerProductSpace

variable {l : ℕ}
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
variable {W : Type*} [AddCommGroup W] [Module ℂ W] {D : ClassicalSpace W}
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] {hd : C.IsHoweDual D}
  {n m c z z' : ℕ} {t : Coord n} {r : Coord m}
open ClassicalSpace Heisenberg
variable {K G H : Type*} [Group K] [Group G] [Group H] [TopologicalSpace K]
  [TopologicalSpace G] [TopologicalSpace H] [CompactSpace K]
  {F : Adapted (C.howeSpace D hd) l} (P : Cover F K)
  (M : C.MatrixModel G) (N : D.MatrixModel H) (A : Oscillator (G × H) l)
  (S T : RootDensity.Signature) (hS : S.Fits C) (hT : T.Fits D) (hc : S.copies = T.copies)
  (hA : Implements F M.rep N.rep A)

def matrixFrames (P : Cover F K) (hc : S.copies = T.copies)
    (hA : Implements F M.rep N.rep A) :
    Oscillator.CartanFrames K A S.copies S.zeroWeights T.zeroWeights
      (M.coord S hS ∘ Prod.fst) (N.coord T hT ∘ Prod.snd) :=
  frames (P.rotations rfl) F M.rep N.rep A hA _ _ (canonical M S hS)
    (fun y ↦ by rw [hc]; exact canonical N T hT y)

include P hc hA in
theorem lemma_6_8 :
    ∃ p q : Seminorm ℂ (Model l), Continuous p ∧ Continuous q ∧
      CoeffBound A.coeff p q (fun g ↦ Oscillator.rate S.copies S.zeroWeights T.zeroWeights
        (M.coord S hS g.1) (N.coord T hT g.2)) ∧
      ∀ g, Oscillator.rate S.copies S.zeroWeights T.zeroWeights
        (M.coord S hS g.1) (N.coord T hT g.2) ≤ ‖A.vacuum g‖ :=
  Oscillator.lemma_6_8 (matrixFrames M N A S T hS hT P hc hA)

include P hc hA in
theorem printed_iff (hM : M.Native) (hN : N.Native) :
    (∃ p q : Seminorm ℂ (Model l), Continuous p ∧ Continuous q ∧
      CoeffBound A.coeff p q (fun g ↦ Oscillator.separated S.copies S.zeroWeights T.zeroWeights
        (M.coord S hS g.1) (N.coord T hT g.2))) ↔ CompactSpace G ∨ CompactSpace H :=
  Oscillator.compact_iff (matrixFrames M N A S T hS hT P hc hA)
    (by rcases S.copies_cases with h|h <;> omega) (hM.continuous_mass S hS)
    (hN.continuous_mass T hT) (hM.compact_mass S hS) (hN.compact_mass T hT)

end BMSZ.Analysis.Symplectic
