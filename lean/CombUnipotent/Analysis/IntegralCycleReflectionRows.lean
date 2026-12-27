import CombUnipotent.Analysis.IntegralCycleReflectionModel

/-! # Identifying the full source orbit and changing the vacuum between painted rows -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.SquareRoot
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open InductionStep Symplectic PolynomialImage
open scoped Classical

open Graded BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal BMSZ.Orbit.MYD
open OrbitFibre OrbitFibre.Polarized DualPart _root_.Quaternionic
variable {S A : Stage} {x : ℕ} {xs : DualPart} {X : Smooth A} {Y : Smooth S}
  {p : Paint (x :: xs)} (s : p.Realizes S) (u : p.tail.Realizes A) (hd : 2 ≤ S.sig.dim)

def orbit : Paint xs → DualPart
  | .plain τ _ _ _ => bvCols xs τ.γ
  | .symp .. => bvCols xs .C
  | .orth .. => bvCols xs .D

theorem orbit_target : (p.program s u hd).orbit = orbit p := by
  cases p with
  | plain τ w h ht =>
    change bvCols S.rows τ.γ = bvCols (_ :: _) τ.γ
    rw [s.rows]
  | symp h t =>
    change bvCols S.rows .C = bvCols (_ :: _) .C
    rw [s.rows]
  | orth h t =>
    change bvCols S.rows .D = bvCols (_ :: _) .D
    rw [s.rows]

theorem orbit_source :
    momentDescent (p.program s u hd).orbit (finrank ℂ A.V) = orbit p.tail := by
  rw [A.dimension_eq]
  have hsucc := s.successor u
  cases p with
  | plain τ w h ht =>
    have e := (Ordinary.lemma_10_10 (Paint.plain_label s) (Paint.plain_label u)
      hsucc τ.isDescent_descended).2
    rw [u.rows] at e
    exact e
  | symp hi t =>
    have ha := Star.labelD hi.tail (Star.descendC' hi t) u.rows u.kind u.sign u.cycle
    rw [Star.tailC] at ha
    have e := (Star.lemma_10_10 (Star.labelC hi t s.rows s.kind s.sign s.cycle) ha hsucc).2
    rw [u.rows] at e
    exact e
  | orth hi t =>
    have ha := Star.labelC hi.tail (descendExtD hi t) u.rows u.kind u.sign u.cycle
    rw [Star.tailD] at ha
    have e := (Star.lemma_10_10 (Star.labelD hi t s.rows s.kind s.sign s.cycle) ha hsucc).2
    rw [u.rows] at e
    exact e

/-- A normalization that depends only on the current group. -/
def fixed (S : Stage) : PolarOrbit.Cover (G S) S.space where
  rep := (cover S.space S.sig.kind 0).rep
  compact := (cover S.space S.sig.kind 0).compact
  onto := (cover S.space S.sig.kind 0).onto
  vacuum :=
    { toFun := fun g ↦ root S.space S.sig.kind g⁻¹
      map_one' := by rw [inv_one,map_one]
      map_mul' := fun g h ↦ by rw [mul_inv_rev,map_mul,mul_comm] }

theorem fixed_normal (S : Stage) : Normal (fixed S) (root S.space S.sig.kind) :=
  fun _ _ ↦ rfl

theorem fixed_correction (S : Stage) : Correction (fixed S) (root S.space S.sig.kind) := by
  refine ⟨0,fun g ↦ ?_⟩
  change root S.space S.sig.kind g⁻¹ * root S.space S.sig.kind g = _
  rw [← map_mul,inv_mul_cancel,map_one,zpow_zero]

variable (a : S.toClassicalGroup.CoverData) (d : A.toClassicalGroup.CoverData)

theorem fixed_covers : Covers (fixed S) (lift a.standard.line) :=
  lift_covers a.standard.line 0

def pairedAt (ys : DualPart) (Y : Smooth S) :=
  RealizedPair ((orbitRanks_placed S.space ys).index (fixed S)) (fixed_covers a)
    (S.native.paths a.finite) (root S.space S.sig.kind) Y

def assignedAt (ys : DualPart) : Prop :=
  S.cycles = stageCycles S (S.native.paths a.finite)
    ((((orbitRanks_placed S.space ys).index (fixed S)).reduced
      (fixed_normal S)).associated (fixed_covers a))

theorem tiny_root (S : Stage) (h : S.sig.dim ≤ 1) (g : G S) :
    root S.space S.sig.kind g * root S.space S.sig.kind g = 1 := by
  by_cases hm : S.sig.kind = .M
  · have hh := S.sig.valid
    rw [hm] at hh
    change S.sig.p = S.sig.q at hh
    have hz : finrank ℂ S.V = 0 := by
      rw [S.dimension_eq]
      unfold RootDensity.Signature.dim at h ⊢
      omega
    have := Module.finrank_zero_iff.mp hz
    rw [← pow_two,square S.space S.sig.kind hm]
    exact detOn_id fun _ _ ↦ Subsingleton.elim _ _
  rw [trivial _ _ hm,MonoidHom.one_apply,one_mul]

theorem start (ys : DualPart) (r : assignedAt a ys) (h : Initial Y) : pairedAt a ys Y :=
  initial_pair _ (fixed_covers a) _ (fixed_normal S) (fixed_correction S)
    (tiny_root S h.size) (PolynomialImage.realization r) h

theorem to_source (e : pairedAt d (orbit p.tail) X) :
    inputPair (p.program s u hd) d X := by
  rw [← orbit_source s u hd] at e
  have h := source_data (s.successor u).dual
  exact RealizedPair.change _ (fixed_covers d) (fixed_normal A) (fixed_correction A)
    u (inputIndex (p.program s u hd)) (lift_covers d.standard.line _) rfl h.1 h.2 e

theorem from_target (e : outputPair (p.program s u hd) a Y) :
    pairedAt a (orbit p) Y := by
  rw [← orbit_target s u hd]
  have h := target_data (s.successor u).dual
  exact RealizedPair.change (outputIndex (p.program s u hd)) (lift_dual_covers a.standard.line _)
    h.1 h.2 s _ (fixed_covers a) rfl (fixed_normal S) (fixed_correction S) e

theorem painted_step (T : InductionStep.Theta S X x)
    (h : Two.Normalized T.Ω a.standard.line d.standard.line)
    (D : T.RowData s u) (prev : Built p.tail X)
    (r : assignedOutput (p.program s u hd) a T.descent.dual)
    (e : pairedAt d (orbit p.tail) X) : pairedAt a (orbit p) T.rep := by
  exact from_target s u hd a (normalized_step _ d a T h s u hd rfl D prev r
    (to_source s u hd d e))

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.SquareRoot
