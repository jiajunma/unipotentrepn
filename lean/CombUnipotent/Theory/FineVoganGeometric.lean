import CombUnipotent.Theory.FineVoganRanks
import CombUnipotent.Theory.FinePureSeries

/-! # The common compact labelling for the ordinary and genuine geometric rows -/

noncomputable section

namespace BMSZ.Theory.FineVogan
open Analysis (Kind)
open Counting Counting.BlockSigns
open scoped Classical
open SplitVogan
open CharacterSpace

open Orbit
open GoodUnitary (Slots)
open FineMatrix (Model Frame)
variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    {C : ClassicalSpace V} {xs : DualPart} {s : Kind} {D : Model C G}
    {h : DualOrbit xs (root s)} {a : Bad.PAP (badDiagram h) s}
    {F : Frame C (nb xs s)} {e : Fin (nb xs s) ≃ Slots (bad xs s)}

open FineExterior (Hom types Projection)
open FineRefine (into projection intersection)
open FineStage (Aligned fullValue bottomValue)
open FineCartan (paint rank)
open FineSections (toParabolic)
variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace D.compact]
    {χ : D.compact →* ℂ} {ζ : D.parabolic F e →* ℂ}
    {Y Z : Action G} {P : GLPrincipal.Stages h a Y Z}

open FinePure (Twist Setup Split)
variable {A : CharacterSpace G}

section
variable [SecondCountableTopology D.compact] [MeasurableSpace D.compact] [BorelSpace D.compact]
    (t : Twist D F e) (hc : D.Coefficients) (B : FineExterior.Compact A D.compact.subtype)

/-- Number the given family by the trivial coordinates of the Cartan sign. -/
def numberingOf : (t.family hc B).J ≃ Fin (Fintype.card (Fin (nb xs s)) + 1) := by
  cases t <;> exact Equiv.refl _

theorem geometry (d : FineMaximal.Geometry D F e t.phase P) (j : (t.family hc B).J) :
    Module.finrank ℂ (Hom (t.family hc B).incl ((t.family hc B).R j) Y) =
        (if numberingOf t hc B j = slot h a then 1 else 0) ∧
    Module.finrank ℂ (Hom (t.family hc B).incl ((t.family hc B).R j) Z) =
        (if numberingOf t hc B j = slot h a then 1 else 0) := by
  cases t with
  | ordinary =>
    exact aligned (ζ := 1) (χ := 1) d.aligned hc continuous_const (D.rho_continuous F hc)
      continuous_const (fun _ ↦ rfl) (projection D F e (numbering h a)) rfl
      (D.projection F e) rfl j
  | genuine u _ hχ =>
    exact aligned (ζ := (GLUnitary.chi _).comp u.map) d.aligned hc
      (GLUnitary.chi_continuous.comp u.cont) (FineExterior.conjugate_continuous
        (D.rho_continuous F hc)) hχ u.phase
      (projection D F e (numbering h a)).conjugate rfl (D.projection F e).conjugate rfl j

end

variable {D₀ : LocalData} {I : Type} {b : A.Block I} {c : b.Chart D₀}
    {t : Setup A xs s}

def order (t : Setup A xs s) : t.family.J ≃ Fin (Fintype.card (Fin (nb xs s)) + 1) := by
  let := borel G
  let : BorelSpace G := ⟨rfl⟩
  exact numberingOf t.twist t.hc (FineMatrix.Native.compactData t.model.compact t.reg)

theorem ranks (d : Split t c h a Z) (j : t.family.J) :
    Module.finrank ℂ (Hom t.family.incl (t.family.R j) d.full) =
        (if order t j = slot h a then 1 else 0) ∧
    Module.finrank ℂ (Hom t.family.incl (t.family.R j) Z) =
        (if order t j = slot h a then 1 else 0) := by
  let := borel G
  let : BorelSpace G := ⟨rfl⟩
  exact geometry t.twist t.hc (FineMatrix.Native.compactData t.model.compact t.reg) d.geometry j

end BMSZ.Theory.FineVogan
