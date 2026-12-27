import CombUnipotent.Theory.CanonicalStandards
import CombUnipotent.Theory.InductionSmallEvaluation
import CombUnipotent.CrossAction.CanonicalWallImage

/-! # Apply the full coherent test once and descend to the two weight stabilizers -/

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

variable {G H I A B C U R S : Type} [Group G] [Group H]
    {G₀ H₀ : Type} [Group G₀] [Group H₀] [Finite G₀] [Finite H₀]
    [Fintype A] [Fintype B] [Fintype C] {m : A × B ↪ C}
    {X : FDRep ℂ G} {Y : FDRep ℂ H} {Z : FDRep ℂ (G × H)}
    {b : Basis A ℂ X.V} {p : Basis B ℂ Y.V} {t : Basis C ℂ Z.V}
    {L : Table A} {M : Table B} {N : Table C}
    (ι : G₀ →* G) (κ : H₀ →* H)
    (s : Evaluation ((realize X).comp ι) A U (U → ℂ))
    (r : Evaluation ((realize Y).comp κ) B R (R → ℂ))
    (q : Evaluation ((realize Z).comp (MonoidHom.prodMap ι κ)) C S (S → ℂ))
    (d : Test I m L M N b s.basal p r.basal t q.basal
      (Wreath.outer (realize X) (realize Y)) (realize Z))
variable {E F : Type} [AddCommGroup E] [Module ℂ E]
    (basis : Basis F ℂ E) (u : F → A) (c : F → B → Comparison C)
    (read : ∀ i j, (c i j).joinedLabel = m (u i,j))

def fromRegular : Standards (stabilized ι κ s r q d) where
  V := E
  I := F
  J := B
  T := C
  linear := basis
  good := p
  small i := b (u i)
  target := t
  matchAt := c
  inclusion i j := by rw [read]; exact stabilized_standard ι κ s r q d _ _

variable (e : SmallEvaluation (fromRegular ι κ s r q d basis u c read))

theorem at_parameter (i : F) (j : B) :
    e.map (e.ev (basis i) ⊗ₜ[ℂ] r.ev (p j)) = q.ev (t (c i j).directLabel) :=
  e.standard_full i j

theorem canonical_9_5
    (a : (e.X ⊗[ℂ] (R → ℂ)) →ₗ[ℂ] (S → ℂ))
    (h : ∀ i j, a (e.ev (basis i) ⊗ₜ[ℂ] r.ev (p j)) = q.ev (t (c i j).directLabel)) :
    a = (stabilized ι κ s r q d).wall.comp (TensorProduct.map e.first LinearMap.id) :=
  e.unique a h

theorem singular_match (x : e.X) (y : R) (w : U)
    (hw : e.first x = s.irr w) :
    ∃! z, q.lift z = m (s.lift w,r.lift y) ∧
      e.map (x ⊗ₜ[ℂ] r.irr y) = q.irr z := by
  let P := stabilized ι κ s r q d
  refine ⟨P.join (w,y),⟨lifted_join ι κ s r q d w y,?_⟩,?_⟩
  · have h := e.extend.tmul x (r.irr y)
    have e' := congrArg (fun z : U → ℂ ↦ P.wall (z ⊗ₜ[ℂ] r.irr y)) hw
    exact h.trans (e'.trans (P.join_irr w y))
  intro z hz
  exact q.lift_injective (hz.1.trans (lifted_join ι κ s r q d w y).symm)

end Langlands

end BMSZ.Theory
