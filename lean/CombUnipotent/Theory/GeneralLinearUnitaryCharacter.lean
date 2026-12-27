import CombUnipotent.Theory.GeneralLinearUnitaryBlocks

/-! # Unitary twists and the real determinant sign in Counting (2.4) -/

noncomputable section

namespace BMSZ.Theory.GLUnitary
open MeasureTheory BMSZ.Orbit
open scoped ComplexConjugate

open GoodUnitary UnitaryLift Matrix

variable {G H : Type} [Group G] [Group H] {ρ : H →* G} {χ : H →* ℂ} {X : Action G}

def twist (ρ : H →* G) (χ : H →* ℂ) (X : Action G) : Action H where
  V := X.V
  act := {
    toFun h := χ h • X.act (ρ h)
    map_one' := by rw [map_one,map_one,map_one,one_smul]
    map_mul' a b := by
      ext x
      rw [map_mul,map_mul,map_mul]
      change (χ a * χ b) • X.act (ρ a) (X.act (ρ b) x) =
        χ a • X.act (ρ a) (χ b • X.act (ρ b) x)
      rw [map_smul,mul_smul] }
  cont h := continuous_const.smul (X.cont _)

theorem twist_apply (h : H) (x : X.V) :
    (twist ρ χ X).act h x = χ h • X.act (ρ h) x := rfl

theorem twist_form (hχ : ∀ h, Complex.normSq (χ h) = 1) (Q : Hermitian X.V)
    (h : H) (x y : X.V) :
    Q.B ((twist ρ χ X).act h x) ((twist ρ χ X).act h y) =
    Q.B (X.act (ρ h) x) (X.act (ρ h) y) := by
  rw [twist_apply,twist_apply,Q.smul,Q.smul_right,← mul_assoc,Complex.mul_conj,
    hχ,Complex.ofReal_one,one_mul]

theorem twist_unitary (ρ : H →* G) (hχ : ∀ h, Complex.normSq (χ h) = 1)
    (hu : Unitarizable X) : Unitarizable (twist ρ χ X) := by
  obtain ⟨Q,hc,hp,hi⟩ := hu
  exact ⟨Q,hc,hp,fun h x y ↦ (twist_form hχ Q h x y).trans (hi _ _ _)⟩

theorem twist_iff (hρ : Function.Surjective ρ) (hχ : ∀ h, Complex.normSq (χ h) = 1) :
    Unitarizable (twist ρ χ X) ↔ Unitarizable X := by
  refine ⟨?_,twist_unitary ρ hχ⟩
  rintro ⟨Q,hc,hp,hi⟩
  refine ⟨Q,hc,hp,?_⟩
  intro g x y
  obtain ⟨h,rfl⟩ := hρ g
  exact (twist_form (X := X) hχ Q h x y).symm.trans (hi h _ _)

/-- One-dimensional induction data with character χ. -/
def line (χ : H →* ℂ) := twist (MonoidHom.id H) χ (trivialLine H)

theorem line_apply (χ : H →* ℂ) (h : H) (z : ℂ) : (line χ).act h z = χ h * z := rfl

theorem line_unitary (hχ : ∀ h, Complex.normSq (χ h) = 1) : Unitarizable (line χ) :=
  twist_unitary _ hχ (trivial_unitary H)

variable {ι : Type} [DecidableEq ι] [Fintype ι]

/-- The sign character on the real general linear group. -/
def signDet (ι : Type) [DecidableEq ι] [Fintype ι] : GL ι ℝ →* ℂ where
  toFun g := if 0 < g.val.det then 1 else -1
  map_one' := by change (if 0 < (1 : Matrix ι ι ℝ).det then (1 : ℂ) else -1) = 1; simp
  map_mul' g h := by
    change (if 0 < (g.val*h.val).det then (1 : ℂ) else -1) = _
    rw [det_mul]
    rcases lt_or_gt_of_ne (GeneralLinearGroup.det_ne_zero g) with hg|hg <;>
      rcases lt_or_gt_of_ne (GeneralLinearGroup.det_ne_zero h) with hh|hh
    · simp [hg.not_gt,hh.not_gt,mul_pos_of_neg_of_neg hg hh]
    · simp [hg.not_gt,hh,(mul_neg_of_neg_of_pos hg hh).not_gt]
    · simp [hg,hh.not_gt,(mul_neg_of_pos_of_neg hg hh).not_gt]
    · simp [hg,hh,mul_pos hg hh]

theorem signDet_apply (g : GL ι ℝ) :
    signDet ι g = if 0 < g.val.det then 1 else -1 := rfl

theorem signDet_cases (g : GL ι ℝ) : signDet ι g = 1 ∨ signDet ι g = -1 := by
  rw [signDet_apply]
  split <;> simp

theorem signDet_continuous : Continuous (signDet ι) := by
  have hd : Continuous (fun g : GL ι ℝ ↦ g.val.det) := Units.continuous_val.matrix_det
  apply continuous_iff_continuousAt.mpr
  intro g
  rcases lt_or_gt_of_ne (GeneralLinearGroup.det_ne_zero g) with hg|hg
  · apply (continuousAt_const (y := (-1 : ℂ))).congr_of_eventuallyEq
    filter_upwards [hd.continuousAt.eventually (gt_mem_nhds hg)] with h hh
    exact ite_eq_right (not_lt.mpr (le_of_lt hh))
  · apply (continuousAt_const (y := (1 : ℂ))).congr_of_eventuallyEq
    filter_upwards [hd.continuousAt.eventually (lt_mem_nhds hg)] with h hh
    exact ite_eq_left hh

end BMSZ.Theory.GLUnitary
