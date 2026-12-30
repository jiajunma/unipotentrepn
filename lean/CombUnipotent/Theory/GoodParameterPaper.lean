import CombUnipotent.Theory.GoodParameterScope
import CombUnipotent.Theory.PaperTheorem

/-! # The row of Theorem 2.1 for a good-parity parameter -/

noncomputable section

namespace BMSZ.Theory.GoodParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open GoodTower
open GoodCoinvariant Analysis.SectionTen.Moment.Cycle.Stabilizer
open FamilyBounds

namespace Catalog
variable {D : LocalData} [LocalAssumptions D] {M : Models}
  (b : Catalog D M) (r : M.Registered) (k : Parameter)

namespace Local
variable {b r} {p : Pairs M}
  {a : SmoothCategory (M.representatives r.stable) (b.charts r)}
  {d : Components (b.charts r) (M.representatives r.stable)}
  (l : b.Local r p a d) (h₀ : (M.tensors r.stable).ZeroSpace (b.charts r))
  (f : Full D ((b.charts r).Unip k.xs k.s k.z) k.xs k.s k.z)

include l h₀ f

/-- All references to the chart, its adjoint action, the real form,
the analytic model and its central ideal are determined. -/
theorem row : Paper.Row (b.scopeData r) (b.Special r k) (Construction.count k.xs k.s k.z) :=
  .other (b.chart k (E := b.scopeData r) (b.position k r))
    (b.adjoint k (E := b.scopeData r)) (a.differentiated (b.position k r))
    (l.model h₀) (GoodTower.parabolic (D := b.scopeData r) (C := b.charts r) k.orbit f)
    (b.maximal k (E := b.scopeData r)) (GoodTower.paper (M.representatives r.stable) k.s k.z)

theorem conclusions :
    Finite (Paper.Classes (b.Special r k)) ∧
    Nat.card (Paper.Classes (b.Special r k)) = Construction.count k.xs k.s k.z ∧
    ∀ X, b.Special r k X → UnitaryLift.Unitarizable X :=
  (l.row k h₀ f).count_and_form

theorem theorem_2_1 {X : Action (M.G k.s k.z)} (h : b.Special r k X) :
    ∃ Q : Hermitian X.V, Continuous (fun u : X.V × X.V ↦ Q.B u.1 u.2) ∧
      Q.Definite 1 ⊤ ∧ ∀ (g : M.G k.s k.z) x y, Q.B (X.act g x) (X.act g y) = Q.B x y :=
  Paper.theorem_2_1 (l.row k h₀ f) h

end Local

end Catalog

end BMSZ.Theory.GoodParameter
