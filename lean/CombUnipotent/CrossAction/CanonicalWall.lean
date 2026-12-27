import CombUnipotent.CrossAction.CanonicalKLV
import CombUnipotent.Continuation.Prop616

/-! # Descend the normalized standard comparison to the actual wall product -/

noncomputable section

namespace BMSZ.Counting.CrossAction
open Module Finset
open scoped Classical TensorProduct LaurentPolynomial

namespace Canonical

open Continuation JInduction Wreath

variable {G H I A B C U R S : Type} [Group G] [Group H] [Finite G] [Finite H]
    [Fintype A] [Fintype B] [Fintype C] {m : A × B ↪ C}
    {X : FDRep ℂ G} {Y : FDRep ℂ H} {Z : FDRep ℂ (G × H)}
    {b : Basis A ℂ X.V} {p : Basis B ℂ Y.V} {t : Basis C ℂ Z.V}
    {L : Table A} {M : Table B} {N : Table C}
    (s : Evaluation (realize X) A U (U → ℂ))
    (r : Evaluation (realize Y) B R (R → ℂ))
    (q : Evaluation (realize Z) C S (S → ℂ))
    (d : Test I m L M N b s.basal p r.basal t q.basal
      (outer (realize X) (realize Y)) (realize Z))

def wall : WallProduct where
  Wb := G
  Wg := H
  bad := X
  good := Y
  whole := Z
  B := A
  C := B
  T := C
  U := U
  R := R
  S := S
  b := s
  g := r
  t := q
  inc := d.klv.map m.injective
  inj := d.prop_6_14.1
  basal i j := ⟨m (i,j),by simpa only [Basis.tensorProduct_apply] using d.prop_6_14.2.2 (i,j)⟩

theorem standard (i : A) (j : B) :
    (wall s r q d).inc (b i ⊗ₜ[ℂ] p j) = t (m (i,j)) := by
  change d.klv.map m.injective (b i ⊗ₜ[ℂ] p j) = _
  simpa only [Basis.tensorProduct_apply] using d.prop_6_14.2.1 (i,j)

theorem prop_6_16 :
    ∃! f : ((U → ℂ) ⊗[ℂ] (R → ℂ)) →ₗ[ℂ] (S → ℂ),
      (∀ x, f (TensorProduct.map s.ev r.ev x) = q.ev ((wall s r q d).inc x)) ∧
      Function.Injective f ∧ ∃ j : U × R → S, Function.Injective j ∧
        ∀ u v, f (s.irr u ⊗ₜ[ℂ] r.irr v) = q.irr (j (u,v)) :=
  s.prop_6_16 r q (wall s r q d).inc (wall s r q d).inj (wall s r q d).basal

theorem label : Function.Injective (wall s r q d).join :=
  (wall s r q d).injective

end Canonical

end BMSZ.Counting.CrossAction
