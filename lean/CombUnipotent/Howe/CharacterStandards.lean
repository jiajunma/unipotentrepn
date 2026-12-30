import CombUnipotent.Howe.CharacterPrincipal

/-! # The oriented standard flag with its mixed normalized character -/

namespace BMSZ.Theory.Langlands.Tests
open Analysis (Kind)
open Analysis.SectionTen.InductionStep ClassicalGroup
open Orbit Counting.Continuation CharacterSpace InducedUnitary
open Orthogonal SmoothInduction
open scoped TensorProduct

variable {T : Tower} {C : Charts T} {S : Stage} {s : Kind} {z : Signs}
    {u : Position C S s z} {L : GoodTower.Atlas T} {d : S.toClassicalGroup.CoverData}
    {P : WallProduct} {q : Standards P} {e : EvaluationData q}
    {M N F : Type} [Group M] [Group N] [Group F]
    {p : Parabolic M (SpecialGroup S)} {b : p.target.Block P.S}

/-- Apply the mixed standard tests at the actual ordinary induction on
the determinant kernel. The maximal flag gives the sequence. Its quotient
gets a filtration in the reading, with the specified mixed coefficients. -/
theorem oriented_of_formula (test : Tests e p b) (hp : p.Formula)
    (ad : p.target.Additive) (i : p.target.Independent)
    {xs : DualPart} (two : TwoOrbits xs s)
    (m : ∀ V, V ∈ (L s z).cw ↔ CasselmanWallach d (operators (pull u.group.toMonoidHom V)))
    (member : ∀ j ∈ T.cw s z, pull (specialMap u) (T.rep s z j) ∈ p.target.cw)
    (c : p.target.ClosedUnderSubobjects) {j : T.A} (hj : j ∈ T.cw s z)
    {B : Action N} {Y : Action F} {W : Action (SpecialGroup S)}
    {δ : T.G s z →* ℂ} {χ : F →* ℂ}
    (R : Restricted (specialMap u) (MonoidHom.id _) B Y Y (T.rep s z j) W δ χ)
    (ht : R.Half) (t : S.G) (odd : δ (u.group t) = -1)
    (stable : ∀ V ∈ p.target.cw, pull (outer t) V ∈ p.target.cw)
    (dis : b.DisjointPull (outer t))
    {U : Action M} (model : (U, W) ∈ p.models) {x : e.X} {y : P.R → ℂ}
    (levi : p.source.trace U = test.levi (x ⊗ₜ[ℂ] y)) :
    (∃ n, p.target.Filtration b.π W n ∧ complexify n =
      P.t.irr.repr (P.wall (e.first x ⊗ₜ[ℂ] y))) ∧
    b.blockProjection (p.target.trace (pull (specialMap u) (T.rep s z j))) = p.target.trace W :=
  oriented_half R t two (L := L) m member c ((L s z).member j hj) b ad i stable dis ht odd
    (test.actual_of_formula hp model levi)

end BMSZ.Theory.Langlands.Tests
