import CombUnipotent.Howe.SignedHistory

/-!
# The first projection for every algebraic history

Work at the level of the actual full quotient before transporting to
the chosen smooth representative. The proof applies to every sequence
of normalized models, including those with zero full lift.
-/
noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open scoped Classical
open Analysis (Kind)
open Analysis.Positive Analysis.Symplectic Analysis.RootDensity Orbit
open Analysis.Positive.ClassicalRoots
open Construction RowCharacters
open BMSZ.AC Analysis.SectionTen.Moment Fock OrbitFibre.Polarized

variable {xs : DualPart} {x : ℕ}

def ProjectsAction {S : ClassicalGroup} (d : S.CoverData) (A : AlgebraicRow S)
    (X : Action S.G) : Prop :=
  A.M.FiniteLength ∧ ∃ j : A.V →ₗ[ℂ] X.V, HC.ProjectsFinite d (operators X) A.M j

theorem ProjectsAction.matched {S : ClassicalGroup} {d : S.CoverData} {A : AlgebraicRow S}
    {X Y : Action S.G} (h : ProjectsAction d A X)
    (a : CasselmanWallach d (operators X)) (b : CasselmanWallach d (operators Y))
    (e : Action.Match X Y) : ProjectsAction d A Y := by
  obtain ⟨hl,j,hj⟩ := h
  exact ⟨hl,_,hj.continuous hl (row_classical S) a.toSmoothModerate b e.f e.onto e.intertwines⟩

variable (P : Choices)

theorem retype_projects {s t : Kind} {z : Signs} (h : s = t)
    {A : AlgebraicRow (groupAt s z)} {i : Index}
    (a : ProjectsAction (cover s z) A ((tower P).rep s z i)) :
    ProjectsAction (cover t z) (retypeRow h A) ((tower P).rep t z i) := by
  subst t
  exact a

theorem AlgebraicSeed.projects {p : Paint []} {A : AlgebraicRow (groupAt p.kind p.sign)}
    (h : AlgebraicSeed p A) : ProjectsAction (cover p.kind p.sign) A (row_rep P p) := by
  obtain ⟨j,hj⟩ := h
  have b := line_cw (cover p.kind p.sign) (first p)
  have hl := hj.length b
  have a : ProjectsAction (cover p.kind p.sign) A (GLUnitary.line (first p).val) :=
    ⟨hl,j,HC.ProjectsFinite.of_coordinates (row_classical _) hj hl⟩
  exact a.matched b (row_smooth P p) (chosen P b)

variable {p : Paint (x :: xs)} {Q : SchrödingerPair (TargetGroup p) (SourceGroup p)}
  {A : AlgebraicRow (SourceGroup p)} {B : AlgebraicRow (TargetGroup p)}

theorem AlgebraicStep.calculated (h : AlgebraicStep p Q A B)
    {X : Action (SourceGroup p).G} [PolynormableSpace ℂ X.V]
    (a : CasselmanWallach Q.source (operators X)) (b : ProjectsAction Q.source A X) :
    ProjectsAction Q.target B (calculation p Q X) := by
  obtain ⟨d,α,β,s,t,Z,M,hm,T,ht,U,hu,rfl⟩ := h
  let := (pullback α β).toAlgebra
  let := (pullback β α).toAlgebra
  obtain ⟨hr,j,hj⟩ := b
  obtain ⟨hl,_,_,l,hL,_⟩ :=
    Z.signed_arrow (P := Q) (B := X) (R := A.M) (M := M) (T := T) (U := U) (j := j)
      (χ := pre p) (ψ := post p) a (pre_square p) (post_square p) hr hj hm ht hu
  exact ⟨hl,l,hL⟩

theorem AlgebraicStep.projects (h : AlgebraicStep p Q A B)
    (a : ProjectsAction Q.source A ((tower P).rep p.kind.dual p.tail.sign (row P p.tail))) :
    ProjectsAction Q.target B (row_rep P p) := by
  have b := tail_smooth P p
  have := b.poly
  exact (h.calculated b a).matched (calculation_cw p Q b) (row_smooth P p)
    (comparison P p Q b (tail_label P p))

theorem AlgebraicHistory.projects {q : Paint xs} {D : AlgebraicRow (groupAt q.kind q.sign)}
    (h : AlgebraicHistory q D) : ProjectsAction (cover q.kind q.sign) D (row_rep P q) := by
  induction xs with
  | nil => exact AlgebraicSeed.projects P h
  | cons y ys ih =>
    obtain ⟨C,hc,Q,hQ⟩ := h
    exact hQ.projects P (retype_projects P q.dual (i := row P q.tail) (ih hc))

end BMSZ.Howe.SmoothTower
