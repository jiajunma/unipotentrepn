import CombUnipotent.Theory.FineMaximalProduct

/-! # Geometric coordinates for the stages without an inner compact assumption -/

noncomputable section

namespace BMSZ.Theory.FineMaximal
open MeasureTheory Matrix
open scoped Classical Matrix.Norms.Operator

open Analysis.OpenCell.Compact
open BMSZ.Orbit
open GoodUnitary (Slots)
open GLPrincipal (Factors upper bottom splitCharacter)
open GLUnitary (twist line)
open FineMatrix (Frame Model)
open Counting Counting.BlockSigns
open FineSections (toParabolic)
variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    {C : ClassicalSpace V} {n : ℕ} {xs : DualPart} {s : Analysis.Kind}
variable [TopologicalSpace G] {h : DualOrbit xs (root s)}
    {a : Bad.PAP (badDiagram h) s} {Y Z : Action G}

/-- Coordinates in the given outer group. Compactness of the inner
model is automatic from its section data. -/
structure Geometry (D : Model C G) (F : Frame C (nb xs s))
    (e : Fin (nb xs s) ≃ Slots (bad xs s)) (ζ : D.parabolic F e →* ℂ)
    (P : GLPrincipal.Stages h a Y Z) : Prop where
  topology : P.top = (inferInstance : TopologicalSpace G)
  parabolic : P.Q = D.parabolic F e
  compact : P.K = D.compact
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
    {ζ : D.parabolic F e →* ℂ} {P : GLPrincipal.Stages h a Y Z}

namespace Geometry
variable (d : Geometry D F e ζ P)
include d

theorem inner : FineStage.StandardCompact P.principal.K := by
  apply from_outer P.principal.K D F e
  intro q hq
  have hQ : q.val ∈ P.Q := by rw [d.parabolic]; exact q.property
  have hK : q.val ∈ P.K := by rw [d.compact]; exact hq
  rw [← d.blocks ⟨q.val,hQ⟩ q rfl]
  exact P.compact _ hK

theorem aligned : FineStage.Aligned D F e ζ P :=
  ⟨d.topology,d.parabolic,d.compact,d.inner,d.modulus,d.directions,d.blocks,d.phase⟩

end Geometry

end BMSZ.Theory.FineMaximal
