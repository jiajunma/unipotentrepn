import CombUnipotent.CrossAction.CanonicalSurvivors

/-! # Restrict the regular comparison to the two actual weight stabilizer homomorphisms -/

noncomputable section

namespace BMSZ.Counting.CrossAction
open Module Finset
open scoped Classical TensorProduct LaurentPolynomial

namespace Canonical

open Continuation JInduction Wreath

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
      (outer (realize X) (realize Y)) (realize Z))

def stabilized : WallProduct where
  Wb := G₀
  Wg := H₀
  bad := FDRep.of ((realize X).comp ι)
  good := FDRep.of ((realize Y).comp κ)
  whole := FDRep.of ((realize Z).comp (MonoidHom.prodMap ι κ))
  B := A
  C := B
  T := C
  U := U
  R := R
  S := S
  b := s
  g := r
  t := q
  inc :=
    { toLinearMap := (d.klv.map m.injective).toLinearMap
      isIntertwining' w := (d.klv.map m.injective).isIntertwining' (ι w.1,κ w.2) }
  inj := d.prop_6_14.1
  basal i j := by
    refine ⟨m (i,j),?_⟩
    change d.klv.map m.injective (s.basal i ⊗ₜ[ℂ] r.basal j) = q.basal (m (i,j))
    simpa only [Basis.tensorProduct_apply] using d.prop_6_14.2.2 (i,j)

theorem stabilized_standard (x : A) (y : B) :
    (stabilized ι κ s r q d).inc (b x ⊗ₜ[ℂ] p y) = t (m (x,y)) := by
  change d.klv.map m.injective (b x ⊗ₜ[ℂ] p y) = _
  simpa only [Basis.tensorProduct_apply] using d.prop_6_14.2.1 (x,y)

theorem stabilized_regular (x : A × B) :
    Singular.regular (stabilized ι κ s r q d) x = m x := by
  apply q.basal.injective
  have h := Singular.regular_spec (stabilized ι κ s r q d) x
  change d.klv.map m.injective ((s.basal.tensorProduct r.basal) x) =
    q.basal (Singular.regular (stabilized ι κ s r q d) x) at h
  exact h.symm.trans (d.prop_6_14.2.2 x)

end Canonical

end BMSZ.Counting.CrossAction
