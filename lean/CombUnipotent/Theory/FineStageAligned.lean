import CombUnipotent.Theory.FineStageInner

/-! # A single set of coordinates for the quotient and the two compact models -/

noncomputable section

namespace BMSZ.Theory.FineStage
open Analysis.OpenCell.Compact
open FineExterior (Picture RightFinite)
open scoped Classical

open BMSZ.Orbit
open GoodUnitary (Slots)
open GLPrincipal (Factors upper bottom splitCharacter)
open GLUnitary (twist line)
open FineMatrix (Frame Model)
open Counting Counting.BlockSigns
open FineSections (toParabolic)
variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    {C : ClassicalSpace V} {n : ℕ} {xs : DualPart} {s : Analysis.Kind}
variable [TopologicalSpace G] [IsTopologicalGroup G] {h : DualOrbit xs (root s)}
    {a : Bad.PAP (badDiagram h) s} {Y Z : Action G}

/-- The geometric identifications between the given induction in
stages and the actual flag. They concern only topology, the choice
of compact, the block quotient and the twisting character. -/
structure Aligned (D : Model C G) (F : Frame C (nb xs s))
    (e : Fin (nb xs s) ≃ Slots (bad xs s)) (ζ : D.parabolic F e →* ℂ)
    (P : GLPrincipal.Stages h a Y Z) : Prop where
  topology : P.top = (inferInstance : TopologicalSpace G)
  parabolic : P.Q = D.parabolic F e
  compact : P.K = D.compact
  inner : StandardCompact P.principal.K
  modulus : letI := P.top
            letI := P.meas
            Continuous P.outer.δ
  directions : ∀ d ∈ P.directions, Direction d
  blocks : ∀ q : P.Q, ∀ v : D.parabolic F e, q.val = v.val → P.t q = FineRefine.blocks D F e v
  phase : letI := P.top
          letI := P.group
          letI := P.meas
          ∀ q : P.Q, ∀ v : D.parabolic F e, q.val = v.val → P.τ (P.S.levi q) = ζ v

variable {D : Model C G} {F : Frame C (nb xs s)} {e : Fin (nb xs s) ≃ Slots (bad xs s)}
    {ζ : D.parabolic F e →* ℂ} {P : GLPrincipal.Stages h a Y Z} [CompactSpace D.compact]

/-- Compact character of the parabolic quotient in the same outer
coordinates as the principal series. -/
def bottomValue (D : Model C G) (F : Frame C (nb xs s))
    (e : Fin (nb xs s) ≃ Slots (bad xs s)) (ζ : D.parabolic F e →* ℂ)
    (h : DualOrbit xs (root s)) (a : Bad.PAP (badDiagram h) s)
    (k : (D.parabolic F e).comap D.compact.subtype) : ℂ :=
  ζ (toParabolic _ _ k) * GLUnitary.realCharacter (hs := h.gl_sorted)
    (underlying _ s a) (D.compactLevi F e k)

/-- The very same section spaces giving the real GL quotient supply
the two compact pictures. No separate realization of the complete
principal series as scalar smooth functions is required. -/
def Aligned.pictures (d : Aligned D F e ζ P) (hc : D.Coefficients) (hz : Continuous ζ) :
    Picture D.compact.subtype (FineRefine.intersection D F e).subtype
      (fullValue D F e ζ (splitCharacter h a)) Y ×
    Picture D.compact.subtype ((D.parabolic F e).comap D.compact.subtype).subtype
      (bottomValue D F e ζ h a) Z := by
  obtain @⟨top,X,J,hδ,hg,H,g,Q,K,meas,dk,E,A,u,t,τ,S,R,w,_,m,l⟩ := P
  obtain ⟨ht,hQ,hK,hw,hd,he,hb,htw⟩ := d
  dsimp only at ht hQ hK hb htw hd he hw
  subst top Q K
  letI := g
  letI := meas
  letI := compact_intersection D F e hc
  have hsrc : Coordinates X (FineRefine.blocks D F e) ζ S (ContinuousLinearEquiv.refl ℂ X.V) := by
    intro q x
    change τ (S.levi q) • X.act (u (S.levi q)) x = _
    rw [htw q q rfl,w.source,hb q q rfl]
    rfl
  have htgt : Coordinates (line (bottom h a)) (FineRefine.blocks D F e) ζ R
      (ContinuousLinearEquiv.refl ℂ ℂ) := by
    intro q x
    change ℂ at x
    change (τ (R.levi q) * bottom h a (u (R.levi q))) * x =
      ζ q * (bottom h a (FineRefine.blocks D F e q) * x)
    rw [← w.compatible,htw q q rfl,w.target,hb q q rfl,mul_assoc]
  have hj : Continuous J.split.δ := (funext hδ).symm ▸ FineSections.modulus_continuous _
  have hv : Continuous (splitCharacter h a) := GLPrincipal.character_continuous _ _
  exact ⟨principal D F e J ζ hc hw hj hv hg hz
      (vector _ _ _ S _ hsrc hd he m),
    (vector _ _ _ R _ htgt hd he l).line⟩

end BMSZ.Theory.FineStage
