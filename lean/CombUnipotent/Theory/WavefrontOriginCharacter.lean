import CombUnipotent.Theory.WavefrontVectorSignedRows

/-! # The scalar source of a low-dimensional parabolic comparison -/

noncomputable section

namespace BMSZ.Theory.WavefrontRow
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open Analysis.QuotientDual Analysis.OpenCell.Kernel
open MeasureTheory Filter Topology
open scoped Classical ContDiff ComplexConjugate

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms
open Analysis.RootDensity Analysis.Positive GoodIntegral.Directional

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

  rowUniform conjugateUniform rowGroup

open Analysis.Symplectic

variable {A : Stage} (d : A.toClassicalGroup.CoverData) (h : A.sig.dim ≤ 1)

/-- The same ordinary line for the two odd orthogonal signatures.
The sign on the negative line is supplied by the full determinant. -/
def originCharacter : UnitaryCharacter A.G :=
  if hm : A.sig.kind = .M then
    GoodParameter.genuine d (GoodOrigin.zero_dim h (by simp [hm])) hm
  else UnitaryCharacter.trivial A.G

def originSign (A : Stage) : Bool := decide (A.sig.kind = .B ∧ A.sig.p = 0)

def origin : Sections A.toClassicalGroup :=
  ⟨ℂ,(originCharacter d h).twist 1⟩

theorem origin_apply (g : A.G) (x : ℂ) :
    (origin d h).τ g x = (originCharacter d h).val g * x := rfl

variable {X : Smooth A} (L : Line X) (hc : L.Correct)

include hc in
theorem origin_formula (g : A.G) :
    L.character.val g =
      choice A.toClassicalGroup (originSign A) g * (originCharacter d h).val g := by
  by_cases hm : A.sig.kind = .M
  · have hz := GoodOrigin.zero_dim h (by simp [hm])
    have hs : originSign A = false := by simp [originSign,hm]
    rw [originCharacter,dite_eq_left hm,hs,show choice A.toClassicalGroup false g = 1 from rfl,one_mul]
    by_cases e : g = 1
    · rw [e,map_one,map_one]
    rw [hc.genuine hm g (GoodParameter.matrix hz g) e,GoodParameter.sign d hz hm g e]
  rw [originCharacter,dite_eq_right hm,show (UnitaryCharacter.trivial A.G).val g = 1 from rfl,mul_one]
  by_cases e : A.sig.kind = .B ∧ A.sig.p = 0
  · rw [show originSign A = true by simp [originSign,e],hc.negative e.1 e.2]
    rfl
  rw [show originSign A = false by simp [originSign,e],hc.ordinary hm (fun hb hp ↦ e ⟨hb,hp⟩)]
  rfl

include hc in
theorem origin_match (g : A.G) (x : ℂ) :
    L.coord.symm ((origin d h).τ g x) =
      choice A.toClassicalGroup (originSign A) g • X.π g (L.coord.symm x) := by
  change L.coord.symm ((originCharacter d h).val g * x) = _
  apply L.coord.injective
  rw [L.coord.apply_symm_apply,map_smul,L.equivariant,L.coord.apply_symm_apply,
    origin_formula d h L hc,smul_eq_mul,← mul_assoc,← mul_assoc,choice_square,one_mul]

theorem origin_series {xs : DualPart} {p : Paint xs} (hx : Series p X) :
    ∃ e : (origin d h).X ≃L[ℂ] X.E, ∀ g x, e ((origin d h).τ g x) =
      choice A.toClassicalGroup (originSign A) g • X.π g (e x) := by
  obtain ⟨l,hl⟩ := hx.verified.2 h
  exact ⟨l.coord.symm,origin_match d h l hl⟩

end BMSZ.Theory.WavefrontRow
