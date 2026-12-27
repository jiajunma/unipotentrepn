import CombUnipotent.Theory.PrincipalFlagPhase

/-! # The metaplectic Cartan retraction and genuine inducing character -/

noncomputable section

namespace BMSZ.Theory.PrincipalFlag
open GoodUnitary (Slots)
open FineMatrix (Frame Model)
open FineRefine (minimal inclusion factors)
open SplitVogan (Torus Character)
open ClassicalSpace (Coord)
open scoped Classical Matrix

open Analysis.SectionTen.InductionStep
open FineMatrix.Native (restricted full character)
variable {n r : ℕ} {b : DualPart} {S : ClassicalGroup}
    {F : Frame S.space n} {e : Fin n ≃ Slots b}
open Counting Counting.BlockSigns Orbit
open GenuineCartan (group orientation phase torus Basis refined refined_factors native inducing)
namespace Cover
variable (d : S.CoverData) (hm : S.sig.kind = .M) (B : Basis F)
    (u : (full S).Lift F e (character S d))

def cartan : Projection (refined d hm B u) where
  torus := project u
  restricts t := by
    apply GenuineCartan.ext
    · rw [projects,diagonal,MonoidHom.comp_apply,refined_factors,diagonal_upper]
    exact (native d hm B u).root_lift t

theorem coordinates (g : minimal (full S) F e) :
    torus n ((cartan d hm B u).torus g) = diagonal (full S) F e g := rfl

theorem unit (g : minimal (full S) F e) :
    g ∈ (cartan d hm B u).kernel ↔
      IsNilpotent (((full S).act g.val).val.toLinearMap - 1) ∧ (root u g : ℂ) = 1 := by
  rw [genuine_unipotent B g]
  exact kernel u g

include B in
theorem alternatives (g : minimal (full S) F e)
    (h : IsNilpotent (((full S).act g.val).val.toLinearMap - 1)) :
    (root u g : ℂ) = 1 ∨ (root u g : ℂ) = -1 := by
  rw [← sq_eq_one_iff,square,(genuine_unipotent B g).mp h,map_one]

variable {xs : DualPart} {F : Frame S.space (nb xs .M)}
    {e : Fin (nb xs .M) ≃ Slots (bad xs .M)} (B : Basis F)
    (u : (full S).Lift F e (character S d))
    (h : DualOrbit xs (Counting.root .M)) (a : Bad.PAP (badDiagram h) .M)

theorem inflation : (inducing d hm B u h a).comp (cartan d hm B u).torus =
    FineRefine.genuineSplit h a u := by
  apply MonoidHom.ext
  intro g
  rw [GenuineCartan.inducing_eq,MonoidHom.comp_apply,GenuineCartan.twist,
    MonoidHom.mul_apply,MonoidHom.comp_apply,MonoidHom.comp_apply,coordinates,
    FineVogan.genuine,ordered]
  rfl

theorem on_unipotent (Q : Basis F) (g : minimal (full S) F e)
    (hg : IsNilpotent (((full S).act g.val).val.toLinearMap - 1)) :
    FineRefine.genuineSplit h a u g = (root u g : ℂ) := by
  rw [FineVogan.genuine,ordered,(genuine_unipotent Q g).mp hg,map_one,map_one,mul_one]
  rfl

theorem deck :
    FineRefine.genuineSplit h a u (refined d hm B u (GenuineCartan.deck _)) = -1 := by
  rw [← inflation d hm B u h a,MonoidHom.comp_apply,Projection.restricts,GenuineCartan.inducing_eq]
  exact GenuineCartan.genuine _

end Cover

end BMSZ.Theory.PrincipalFlag
