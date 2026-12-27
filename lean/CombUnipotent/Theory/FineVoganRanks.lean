import CombUnipotent.Theory.FineVoganFlag

/-! # The same precise fine multiplicity in the full series and the parabolic quotient -/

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

/-- The signed compact coordinates of the full and partial flags give
the identical indicator, including for a common genuine twist. -/
theorem aligned (d : Aligned D F e ζ P) (hc : D.Coefficients) (hz : Continuous ζ)
    {ρ : D.compact →* Matrix (Fin (nb xs s)) (Fin (nb xs s)) ℂ}
    (hρ : Continuous ρ) (hχ : Continuous χ)
    (phase : ∀ k, ζ (toParabolic (D.parabolic F e) D.compact k) = χ k.val)
    (Q : Projection (e.trans ((numbering h a).trans (FineCartan.index _)))
      (intersection D F e).subtype ρ)
    (q : Q.q = (projection D F e (numbering h a)).q)
    (R : Projection e ((D.parabolic F e).comap D.compact.subtype).subtype ρ)
    (r : R.q = (D.projection F e).q)
    (l : Fin (Fintype.card (Fin (nb xs s)) + 1)) :
    Module.finrank ℂ (Hom D.compact.subtype (types ρ χ l) Y) =
        (if l = slot h a then 1 else 0) ∧
    Module.finrank ℂ (Hom D.compact.subtype (types ρ χ l) Z) =
        (if l = slot h a then 1 else 0) := by
  obtain ⟨T,U⟩ := d.pictures hc hz
  have h₁ : fullValue D F e ζ (GLPrincipal.splitCharacter h a) =
      fun k ↦ χ k.val * GLUnitary.realCharacter (paint _ (rank h a)) (Q.q k) := by
    rw [q]
    funext k
    exact congrArg₂ (· * ·) (phase (into D F e k)) (FineRefine.split_restriction D h a F e k)
  have h₂ : bottomValue D F e ζ h a =
      fun k ↦ χ k.val * GLUnitary.realCharacter (xs := bad xs s) (hs := h.gl_sorted)
        (underlying _ s a) (R.q k) := by
    rw [r]
    funext k
    exact congrArg₂ (· * ·) (phase k) rfl
  rw [h₁] at T
  rw [h₂] at U
  have hT := (Q.multiplicity (paint _ (rank h a)) χ T hρ hχ).2.1 l
  have hU := (R.multiplicity (hb := h.gl_sorted) (underlying _ s a) χ U hρ hχ).2.1 l
  rw [full_sum] at hT
  simp only [Fin.ext_iff,slot]
  exact ⟨hT,hU.trans (congrArg (fun m : ℕ ↦ if l.val = m then 1 else 0) (bottom_sum h a))⟩

end BMSZ.Theory.FineVogan
