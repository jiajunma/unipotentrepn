import CombUnipotent.Theory.FineMaximal

/-! # A common test family over all real block sign parameters -/

noncomputable section

namespace BMSZ.Theory.FinePure
open BMSZ.Orbit
open GoodUnitary (Slots)
open FineMatrix (Model Frame)
open Counting Counting.BlockSigns
open scoped Classical

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {C : ClassicalSpace V}
    {D : Model C G} {n : ℕ} {b : DualPart} {F : Frame C n} {e : Fin n ≃ Slots b}

/-- The ordinary convention and the positive square root convention.
The root and its parabolic lift are fixed before varying the signs. -/
inductive Twist (D : Model C G) (F : Frame C n) (e : Fin n ≃ Slots b)
  | ordinary
  | genuine {χ : D.compact →* ℂ} (u : D.Lift F e χ)
      (half : FineExterior.Half (D.rho F) χ) (continuous : Continuous χ)

namespace Twist

def phase (t : Twist D F e) : D.parabolic F e →* ℂ :=
  match t with
  | .ordinary => 1
  | .genuine u _ _ => (GLUnitary.chi _).comp u.map

variable {A : CharacterSpace G} [SecondCountableTopology D.compact]
    [CompactSpace D.compact] [MeasurableSpace D.compact] [BorelSpace D.compact]

def family (t : Twist D F e) (hc : D.Coefficients) (B : FineExterior.Compact A D.compact.subtype) :
    FineExterior.Family A :=
  match t with
  | .ordinary => D.ordinaryFamily F hc B
  | .genuine _ _ hχ => D.genuineFamily F hc B hχ

variable {xs : DualPart} {s : Analysis.Kind} {h : DualOrbit xs (root s)}
    {a : Bad.PAP (badDiagram h) s} {Y Z : Action G} {P : GLPrincipal.Stages h a Y Z}
    {F : Frame C (nb xs s)} {e : Fin (nb xs s) ≃ Slots (bad xs s)}

theorem models (t : Twist D F e) (hc : D.Coefficients) (B : FineExterior.Compact A D.compact.subtype)
    (d : FineMaximal.Geometry D F e t.phase P) :
    FineExterior.Model Y (t.family hc B) ∧ FineExterior.Model Z (t.family hc B) := by
  cases t with
  | ordinary => exact d.aligned.ordinary B hc
  | genuine u hs hχ => exact d.aligned.genuine B hc u hs hχ

end Twist

end BMSZ.Theory.FinePure
