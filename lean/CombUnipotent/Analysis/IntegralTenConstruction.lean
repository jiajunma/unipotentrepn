import CombUnipotent.Analysis.IntegralTenAdvance
import CombUnipotent.Analysis.IntegralTenSmall

/-! # The initial character and induction through all full lifts -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

universe u
namespace InductionStep
open BMSZ.Analysis.Positive
open scoped ComplexConjugate

open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial
variable {S A : Stage} {x : ℕ}

/-- The base data identify the given character, its cycle at the origin
and the scalar realization of the invariant center in dimension at most one. -/
structure Initial (X : Smooth A) where
  size : A.sig.dim ≤ 1
  line : Line X
  sign : A.sig.kind = .M → ∀ g, A.native.defining.data.rep g = 1 → g ≠ 1 →
    line.character.val g = -1
  scalar : ∀ z, A.center.incl z = algebraMap ℂ A.R (A.center.character A.rows z)
  cat : Category A
  origin : A.cycles.has X.π A.cycle

namespace Initial
variable {X : Smooth A} (B : Initial X)
include B

theorem genuine : Genuine A.native.defining X.π := by
  intro ha g h hn u
  apply B.line.coord.injective
  rw [B.line.equivariant,B.sign ha g h hn,neg_one_mul,map_neg]

theorem central : Infinitesimal X.d A.center.incl (A.center.character A.rows) := by
  intro z u
  rw [B.scalar,AlgHom.commutes,Algebra.algebraMap_eq_smul_one,LinearMap.smul_apply,
    one_apply_eq_self]

theorem result : Result X := by
  have h := B.cat.primitive.algebraic B.origin B.line.nonzero B.line.irreducible
    X.compat B.central
  have : FiniteDimensional ℂ X.E :=
    FiniteDimensional.of_injective B.line.coord.toLinearEquiv.toLinearMap B.line.coord.injective
  have hc : @CompleteSpace X.E (IsTopologicalAddGroup.rightUniformSpace _) := by
    let : UniformSpace X.E := IsTopologicalAddGroup.rightUniformSpace _
    let : IsUniformAddGroup X.E := isUniformAddGroup_of_addCommGroup
    exact FiniteDimensional.completeSpace ℂ X.E
  refine ⟨B.line.nonzero,B.line.irreducible,⟨B.line.witness (small_rank B.size)⟩,
    B.genuine,B.origin,h.2,B.central,?_,hc⟩
  rw [← h.1]
  exact Set.ext fun _ ↦ ⟨fun hr y _ ↦ hr y,fun hr y ↦ hr y (by
    unfold FiniteOrbit
    infer_instance)⟩

end Initial

/-- The recursive construction as a family indexed by the actual representation.
The data at an arrow are for the same integral that supplies the cycles. -/
inductive Construction : {S : Stage} → Smooth S → Prop where
  | start {A : Stage} {X : Smooth A} (B : Initial X) : Construction X
  | step {S A : Stage} {x : ℕ} {X : Smooth A} (T : Theta S X x) (D : T.Theory)
      (cycles : ∀ b : Witness X, ∀ Λ : T.Integral b, Nonempty (T.Matching b Λ))
      (previous : Construction X) : Construction T.rep

namespace Construction
variable {X : Smooth S}

theorem induction (h : Construction X) : Predecessor S ∧ Result X := by
  induction h with
  | start B => exact ⟨small_predecessor B.size,B.result⟩
  | step T D h _ ih => exact ⟨T.descent.predecessor,T.advance D ih.1 ih.2 h⟩

theorem theorem_10_9 (h : Construction X) : Result X := h.induction.2

theorem theorem_5_1 (h : Construction X) :
    Nontrivial X.E ∧ Positive.Irreducible (fun g ↦ (X.π g).toLinearMap) ∧
    (∃ B : Form X.E, UnitaryForm (fun g ↦ X.π g) B) ∧
    Genuine S.native.defining X.π ∧ annihilator X.d = S.ideal ∧
    S.cycles.has X.π S.cycle ∧ S.cycle ≠ 0 := by
  have r := h.theorem_10_9
  obtain ⟨b⟩ := r.unitary
  exact ⟨r.nonzero,r.simple,⟨_,b.form⟩,r.genuine,r.annihilator_eq,r.cycle,r.visible⟩

end Construction

end InductionStep

end BMSZ.Analysis.SectionTen
