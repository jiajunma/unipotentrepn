import CombUnipotent.Howe.HistoryArrow
import CombUnipotent.Howe.VacuumModel
import CombUnipotent.Howe.SmoothFormula

/-!
# Full algebraic rows of JAMS (3.16)

Record the seed on its actual line and each successor on the quotient
by the full polynomial relations. The normalization after the output
sign depends only on the new group. No length, comparison arrow,
cycle, or choice of an irreducible quotient enters the recursion.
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

def retypeRow {s t : Kind} {z : Signs} (h : s = t) (A : AlgebraicRow (groupAt s z)) :
    AlgebraicRow (groupAt t z) := h ▸ A

def AlgebraicSeed (p : Paint []) (A : AlgebraicRow (groupAt p.kind p.sign)) : Prop :=
  ∃ j : A.V →ₗ[ℂ] ℂ,
    RealizesFinite (cover p.kind p.sign) (operators (GLUnitary.line (first p).val)) A.M j

def AlgebraicStep (p : Paint (x :: xs)) (Q : SchrödingerPair (TargetGroup p) (SourceGroup p))
    (A : AlgebraicRow (SourceGroup p)) (B : AlgebraicRow (TargetGroup p)) : Prop :=
  ∃ (d : ℕ) (α : (Fin d → ℂ) →ₗ[ℂ] ((SourceGroup p).V →ₗ[ℂ] (TargetGroup p).V))
    (β : (Fin d → ℂ) →ₗ[ℂ] ((TargetGroup p).V →ₗ[ℂ] (SourceGroup p).V)),
    letI := (pullback α β).toAlgebra
    letI := (pullback β α).toAlgebra
    ∃ (a : ClassicalLift.Points (SourceGroup p) → Pol (Fin d) → Pol (Fin d))
      (b : TargetMove (Poly (SourceGroup p).V) (Poly (TargetGroup p).V)
        (ClassicalLift.Points (TargetGroup p)) a)
      (Z : BMSZ.AC.Model (ClassicalLift.source (TargetGroup p) (SourceGroup p))
        (ClassicalLift.target (TargetGroup p) (SourceGroup p)) α β b)
      (M : HC (ClassicalLift.source (TargetGroup p) (SourceGroup p)) A.V),
      HC.Signed Q.source (pre p) A.M M ∧
      ∃ T : HC (ClassicalLift.target (TargetGroup p) (SourceGroup p)) (Z.Full M),
        Z.Realizes M T ∧
        ∃ U : HC (rowCover (TargetGroup p)) (Z.Full M),
          HC.Signed Q.target (post p) T U ∧ B = ⟨Z.Full M,U⟩

def AlgebraicHistory : {ys : DualPart} → (p : Paint ys) →
    AlgebraicRow (groupAt p.kind p.sign) → Prop
  | [], p, A => AlgebraicSeed p A
  | _ :: _, p, B =>
      ∃ A : AlgebraicRow (groupAt p.tail.kind p.tail.sign), AlgebraicHistory p.tail A ∧
      ∃ Q : SchrödingerPair (TargetGroup p) (SourceGroup p), AlgebraicStep p Q (retypeRow p.dual A) B

theorem algebraic_seed (p : Paint []) :
    ∃ A : AlgebraicRow (groupAt p.kind p.sign), AlgebraicSeed p A := by
  let π := operators (GLUnitary.line (first p).val)
  let d := cover p.kind p.sign
  obtain ⟨M,⟨h,_⟩,_⟩ := finite_coordinates d (row_classical _) (row_real _ d) (line_cw d (first p))
  exact ⟨⟨FinitePart _ π,M⟩,_,h⟩

theorem algebraic_step (p : Paint (x :: xs)) (Q : SchrödingerPair (TargetGroup p) (SourceGroup p))
    (A : AlgebraicRow (SourceGroup p)) :
    ∃ B : AlgebraicRow (TargetGroup p), AlgebraicStep p Q A B := by
  obtain ⟨d,α,β,a,b,Z,_,_⟩ := vacuum_model Q
  let := (pullback α β).toAlgebra
  let := (pullback β α).toAlgebra
  obtain ⟨M,hm,_⟩ := input_sign p Q A.M (row_classical _) (row_real _ Q.source)
  have ht := (actual_sheets Q.dual Z.chart.dual).2
  obtain ⟨T,hT,_⟩ := Z.realization ht (pair_squares Q.dual Z.chart.dual) _ M
  obtain ⟨U,hU,_⟩ := HC.transport_sign Q.target (post p) T ht (row_classical _)
    (ClassicalLift.real_lifts Q).2 (row_real _ Q.target) (post_square p)
  exact ⟨⟨Z.Full M,U⟩,d,α,β,a,b,Z,M,hm,T,hT,U,hU,rfl⟩

theorem algebraic_exists (p : Paint xs) :
    ∃ A : AlgebraicRow (groupAt p.kind p.sign), AlgebraicHistory p A := by
  induction xs with
  | nil => exact algebraic_seed p
  | cons x xs ih =>
    obtain ⟨A,hA⟩ := ih p.tail
    obtain ⟨B,hB⟩ := algebraic_step p (pair (row_pair p)) (retypeRow p.dual A)
    exact ⟨B,A,hA,_,hB⟩

end BMSZ.Howe.SmoothTower
