import CombUnipotent.CountingProof.HOneWActionOp
import CombUnipotent.CountingProof.HOneQRight
import Mathlib.GroupTheory.Coset.Basic

noncomputable section

namespace BMSZ.Counting.Hecke

open Module
open BMSZ.Counting.Continuation
open scoped Classical

variable {H G C : Type} [Group H] [Group G]

/-- Multiplication by a chosen representative of a left coset. -/
def cosetMap (φ : H →* G) (p : (G ⧸ φ.range) × H) : G :=
  p.1.out * φ p.2

/-- The regular representation with right factor restricted along the integral group. -/
def ambientAction (φ : H →* G) : Representation ℂ (G × H) (G → ℂ) :=
  (doubleAction G).comp ((MonoidHom.id G).prodMap φ)

/-- Restriction to one row of a system of coordinates. -/
def cosetSlice (e : C × H ≃ G) (v : G → ℂ) (c : C) : H → ℂ :=
  fun x => v (e (c,x))

/-- The coordinate map formed by an independent expansion on each coset. -/
def cosetCoordinates [Fintype H] (e : C × H ≃ G) (d : Basis H ℂ (H → ℂ)) :
    (G → ℂ) ≃ₗ[ℂ] (C × H → ℂ) :=
  (LinearEquiv.funCongrLeft ℂ ℂ e).trans
    ((LinearEquiv.curry ℂ ℂ C H).trans
      ((LinearEquiv.piCongrRight (fun (_ : C) => d.equivFun)).trans
        (LinearEquiv.curry ℂ ℂ C H).symm))

/-- The basis transported from the integral regular basis on every row. -/
def cosetBasis [Fintype C] [Fintype H] (e : C × H ≃ G) (d : Basis H ℂ (H → ℂ)) :
    Basis (C × H) ℂ (G → ℂ) :=
  Basis.ofEquivFun (cosetCoordinates e d)

end BMSZ.Counting.Hecke
