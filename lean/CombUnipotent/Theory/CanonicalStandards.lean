import CombUnipotent.Theory.InductionCoherent
import CombUnipotent.CrossAction.CanonicalWall

/-! # Obtain the standard induction square directly from the coherent comparison -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

namespace Langlands
open Counting.Continuation Counting.CrossAction Counting.CrossAction.Canonical
open Counting.JInduction Counting.Wreath Module
open scoped TensorProduct

variable {G H I A B C U R S : Type} [Group G] [Group H] [Finite G] [Finite H]
    [Fintype A] [Fintype B] [Fintype C] {m : A × B ↪ C}
    {X : FDRep ℂ G} {Y : FDRep ℂ H} {Z : FDRep ℂ (G × H)}
    {b : Basis A ℂ X.V} {p : Basis B ℂ Y.V} {t : Basis C ℂ Z.V}
    {L : Table A} {M : Table B} {N : Table C}
    (s : Evaluation (realize X) A U (U → ℂ))
    (r : Evaluation (realize Y) B R (R → ℂ))
    (q : Evaluation (realize Z) C S (S → ℂ))
    (d : Test I m L M N b s.basal p r.basal t q.basal
      (Wreath.outer (realize X) (realize Y)) (realize Z))
variable {E F : Type} [AddCommGroup E] [Module ℂ E]
    (basis : Basis F ℂ E) (u : F → A) (c : F → B → Comparison C)
    (read : ∀ i j, (c i j).joinedLabel = m (u i,j))

/-- The GL input is its ordinary standard basis and the bad-factor
label of each standard. The Cartan comparison supplies the two
readings in the large group. -/
def fromCanonical : Standards (Canonical.wall s r q d) where
  V := E
  I := F
  J := B
  T := C
  linear := basis
  good := p
  small i := b (u i)
  target := t
  matchAt := c
  inclusion i j := by rw [read]; exact Canonical.standard s r q d _ _

include d read in
theorem direct_comparison (i : F) (j : B) :
    (Canonical.wall s r q d).inc (b (u i) ⊗ₜ[ℂ] p j) = t (c i j).directLabel := by
  rw [(c i j).equal,read,Canonical.standard]

include read in
/-- Equality of maps on the regular coherent spaces, retaining
the direct Cartan labels on the left. -/
theorem canonical_9_4 :
    (basis.tensorProduct p).constr ℂ (fun ij ↦ t (c ij.1 ij.2).directLabel) =
    (Canonical.wall s r q d).inc.toLinearMap.comp
      (TensorProduct.map (basis.constr ℂ fun i ↦ b (u i)) LinearMap.id) :=
  (fromCanonical s r q d basis u c read).lemma_9_4

end Langlands

end BMSZ.Theory
