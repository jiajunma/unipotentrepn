import CombUnipotent.Analysis.IntegralCycleFamilyMake

/-! # Strict margins and the choice of a single source pairing -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open InductionStep BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open MeasureTheory QuotientDual Symplectic PolynomialImage Heisenberg
open scoped Classical Fibres
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

open SquareRoot

variable {S A : Stage} {x : ℕ} {xs : DualPart} {X : Smooth A} {p : Paint (x :: xs)}
  (s : p.Realizes S) (u : p.tail.Realizes A) (hd : 2 ≤ S.sig.dim)
  {U R : ClassicalGroup} (F : ClassicalGroup.Family A.toClassicalGroup U R S.sig.kind
    (p.program s u hd).orbit A.signs)
  (e : F.S (picked (p.program s u hd)) = S.toClassicalGroup)

include F in
/-- The same exponent satisfies both strict inequalities before choosing
the pairings of the principal series. -/
theorem margins (h : Predecessor A) :
    A.sig.kind.nu A.sig.dim + A.sig.kind.extra - S.sig.dim < A.order ∧
    -(kappa S.sig.kind (p.program s u hd).orbit.sum (A.signs.1+A.signs.2) : ℝ) - 1 <
      A.order := by
  have h₀ := (s.successor u).over h
  have hκ := (F.split (p.program s u hd).setup (p.program s u hd).member
    (picked (p.program s u hd))).kappa
  have hs : (F.S (picked (p.program s u hd))).sig.dim = S.sig.dim :=
    congrArg (fun z : Signs ↦ z.1 + z.2) (F.signs _)
  rw [F.kind,hs] at hκ
  rw [← hκ]
  exact h₀

theorem switch_witness (T : InductionStep.Theta S X x) (P : Program S A)
    (hp : Predecessor A) {b : Witness X} (hb : T.Source P b) (c : Witness X) :
    T.Source P c :=
  ⟨hb.nonzero,hb.base,hb.base_simple,hb.base_genuine,hb.twisted,hb.simple,hb.genuine,
    twist_unitary T.before c.form,T.bound_input c,hb.over,hb.doubling,T.integral_exists c hp⟩

/-- The input to the two principal series statements uses a single
pairing of our choice. No arbitrary test exponent occurs. -/
def PrincipalAt (X : Smooth A) :=
  (-(kappa S.sig.kind (p.program s u hd).orbit.sum (A.signs.1+A.signs.2) : ℝ) - 1 <
    A.order) → ∃ b : Witness X, F.PrincipalData X.π b.pair A.cycle

theorem fixed_rows (a : S.toClassicalGroup.CoverData)
    (r : S.cycles = lines a (orbit p)) (ht : AmbientTests F) (hc : FixedReadings F)
    (hp : Predecessor A) (h : PrincipalAt s u hd F X)
    (L : Last p S)
    (D : Differential (S := S) (place F _ e) (incoming s u hd F) X) :
    FixedRows (make s u hd F X e D ht L) (p.program s u hd) := by
  obtain ⟨b,hb⟩ := h (margins s u hd F hp).2
  rintro ⟨c,hc'⟩
  exact ⟨b,U,R,F,switch_witness _ _ hp hc' b,
    make_selected s u hd F L X ht e D hc a r,ht,hc,hb⟩

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
