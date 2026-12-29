import CombUnipotent.Howe.ProjectionCycle

/-!
# The test on simple factors from the hypotheses of Lemma 10.8

The infinitesimal character on the ambient full lift passes to every
layer. Apply the primitive ideal and open-support inputs only to the
simple layer. No nonvanishing of the kernel is assumed.
-/

noncomputable section
namespace BMSZ.Theory.Paper.Howe
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Howe.SmoothTower InducedUnitary
open Analysis.Positive Analysis.Symplectic Analysis.StarExact _root_.ILS
open scoped Classical
open Analysis.SectionTen.Moment Analysis.QuotientDual

variable {G : Type} [Group G] {X Y : Action G} {C : Associated.{0} G}
  {R : Type} [Ring R] [Algebra ℂ R] {Z : Type} {ι : Z → R} {χ : Z → ℂ}
  {D : Directions G R} {d : R →ₐ[ℂ] Module.End ℂ X.V}
  {K : Type} [Group K] {i : K →* G} {I : Set R}
  {V J : Type} [AddCommGroup V] [Module ℂ V] [Fintype J]
  {xs : DualPart} {P : Paths V G J} {O : OrbitRanks V xs}
  [PolynormableSpace ℂ X.V]

theorem visible_of_primitive (p : Primitive C D i ι χ I P O)
    (hd : Compatible D (operators X) d) (hz : Infinitesimal d ι χ)
    (M : Invariant (operators X)) : Visible (X := X) C M := by
  intro N hN c hc
  have h := hd.derived.stable
  exact (p.algebraic hc (layer_nonzero M N hN.1) (simple M N hN)
    (hd.subquotient h M N) (hz.subquotient h M N)).2

theorem visible_character {S : Stage} {X : Action S.G}
    {P : Paths S.V S.G J} {O : OrbitRanks S.V xs} [PolynormableSpace ℂ X.V]
    {d : S.R →ₐ[ℂ] Module.End ℂ X.V}
    (p : Primitive S.cycles S.dirs S.native.K.subtype S.center.incl
      (S.center.character S.rows) S.ideal P O)
    (hd : Compatible S.dirs (operators X) d)
    (hz : Infinitesimal d S.center.incl (S.center.character S.rows))
    (M : Invariant (operators X)) : Visible (X := X) S.cycles M :=
  visible_of_primitive (X := X) p hd hz M

end BMSZ.Theory.Paper.Howe
