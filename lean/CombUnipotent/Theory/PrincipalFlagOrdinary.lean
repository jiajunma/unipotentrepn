import CombUnipotent.Theory.PrincipalFlagCharacter

/-! # The actual split orthogonal retraction and its unipotent kernel -/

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
open Analysis (Kind)
open OrthogonalCartan (Basis refined inducing refined_factors)

namespace Ordinary
variable (d : S.CoverData) (hm : S.sig.kind ≠ .M) (B : Basis F r) (e : Fin n ≃ Slots b)

def cartan : Projection (refined d hm B e) where
  torus := diagonal (restricted S) F e
  restricts a := by
    rw [diagonal,MonoidHom.comp_apply,refined_factors,diagonal_upper]

theorem continuous : Continuous (cartan d hm B e).torus :=
  continuous_diagonal (FineMatrix.Native.restricted_coefficients S) F e

theorem kernel (hr : r ≤ 1) (g : minimal (restricted S) F e) :
    g ∈ (cartan d hm B e).kernel ↔
      IsNilpotent (((restricted S).act g.val).val.toLinearMap - 1) :=
  (ordinary_unipotent B hr g).symm

theorem factorization (hr : r ≤ 1) (g : minimal (restricted S) F e) :
    ∃! a : Torus n, IsNilpotent
      (((restricted S).act ((refined d hm B e a)⁻¹ * g).val).val.toLinearMap - 1) := by
  have test (a : Torus n) : IsNilpotent
      (((restricted S).act ((refined d hm B e a)⁻¹ * g).val).val.toLinearMap - 1) ↔
      a = (cartan d hm B e).torus g := by
    rw [← kernel d hm B e hr]
    change (cartan d hm B e).torus _ = 1 ↔ _
    rw [map_mul,map_inv,Projection.restricts,inv_mul_eq_one]
  exact ⟨_,(test _).mpr rfl,fun a ha ↦ (test a).mp ha⟩

variable {s : Kind} {xs : DualPart} {F : Frame S.space (nb xs s)}
    (B : Basis F (OrthogonalCartan.spare s)) (e : Fin (nb xs s) ≃ Slots (bad xs s))
    (h : DualOrbit xs (root s)) (a : Bad.PAP (badDiagram h) s)

theorem inflation : (inducing d hm B e h a).comp (cartan d hm B e).torus =
    FineRefine.split (restricted S) h a F e := by
  apply MonoidHom.ext
  intro g
  rw [OrthogonalCartan.inducing_eq,principal]
  rfl

theorem trivial (Q : Basis F r) (hr : r ≤ 1) (g : minimal (restricted S) F e)
    (hg : IsNilpotent (((restricted S).act g.val).val.toLinearMap - 1)) :
    FineRefine.split (restricted S) h a F e g = 1 := by
  rw [principal,(ordinary_unipotent Q hr g).mp hg,map_one,map_one]

end Ordinary

end BMSZ.Theory.PrincipalFlag
