import CombUnipotent.CrossAction.CanonicalStabilizer

/-! # The surviving regular preimage and the exact orientation criterion on the wall -/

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

theorem lifted_join (u : U) (v : R) :
    q.lift ((stabilized ι κ s r q d).join (u,v)) = m (s.lift u,r.lift v) := by
  have e := Singular.join_spec (stabilized ι κ s r q d) (u,v)
  exact e.trans (stabilized_regular ι κ s r q d (s.lift u,r.lift v))

theorem image (z : S) :
    z ∈ Set.range (stabilized ι κ s r q d).join ↔ q.lift z ∈ Set.range m := by
  have h : Singular.regular (stabilized ι κ s r q d) = m :=
    funext (stabilized_regular ι κ s r q d)
  refine (Singular.join_range (stabilized ι κ s r q d) z).trans ?_
  exact iff_of_eq (congrArg (fun f : A × B → C ↦ q.lift z ∈ Set.range f) h)

theorem join_bijective (hm : Function.Surjective m) :
    Function.Bijective (stabilized ι κ s r q d).join :=
  ⟨WallProduct.injective _,fun z ↦ (image ι κ s r q d z).mpr (hm _)⟩

theorem image_side {W V : Type} [Group W] [Group V] [MulAction W (A × B)] [MulAction V C]
    {e : W →* V} (a : Frames e m) (z : S) :
    z ∈ Set.range (stabilized ι κ s r q d).join ↔ a.side (q.lift z) = false :=
  (image ι κ s r q d z).trans (a.in_image (q.lift z))

include d in
theorem killed_iff (i : A) (j : B) :
    q.ev (q.basal (m (i,j))) = 0 ↔
      s.ev (s.basal i) = 0 ∨ r.ev (r.basal j) = 0 := by
  let P := stabilized ι κ s r q d
  have e : q.ev (q.basal (m (i,j))) = P.wall
      (TensorProduct.map s.ev r.ev ((s.basal.tensorProduct r.basal) (i,j))) :=
    (congrArg (fun k ↦ q.ev (q.basal k)) (stabilized_regular ι κ s r q d (i,j)).symm).trans
      (Singular.evaluation P (i,j))
  rw [Basis.tensorProduct_apply,TensorProduct.map_tmul] at e
  have hi : Function.Injective P.wall := P.product.onWall_injective P.t P.inc P.inj
  rw [e]
  have a : P.wall (s.ev (s.basal i) ⊗ₜ[ℂ] r.ev (r.basal j)) = 0 ↔
      s.ev (s.basal i) ⊗ₜ[ℂ] r.ev (r.basal j) = 0 := map_eq_zero_iff P.wall hi
  refine a.trans ⟨fun h ↦ ?_,?_⟩
  · by_contra! hn
    obtain ⟨u,rfl⟩ := s.survives i hn.1
    obtain ⟨v,rfl⟩ := r.survives j hn.2
    rw [s.hit,r.hit,← Basis.tensorProduct_apply] at h
    exact (s.irr.tensorProduct r.irr).ne_zero _ h
  rintro (h|h) <;> simp [h]

end Canonical

end BMSZ.Counting.CrossAction
