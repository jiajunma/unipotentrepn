import CombUnipotent.Analysis.NativeRallisSourceOrbit

/-! # A separating averaged Hilbert norm from finite length -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open BMSZ.Howe.Scale OpenCell OpenCell.Compact Filter Topology
open scoped Classical Matrix.Norms.Operator SchwartzMap

namespace SourceNorms
open _root_.BMSZ.Analysis.Positive NativeCoordinates MeasureTheory StarExact OpenCell.Induction

variable {A : ClassicalGroup}

open scoped InnerProductSpace

variable {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  {π : A.G →* (E →L[ℂ] E)} {d : A.CoverData}

omit [IsUniformAddGroup E] in
theorem add_functional (p : Seminorm ℂ E) (hp : Continuous p) (hf : HasForm p)
    (L : E →L[ℂ] ℂ) :
    ∃ q : Seminorm ℂ E, Continuous q ∧ HasForm q ∧
      ∀ x, q x = 0 → p x = 0 ∧ L x = 0 := by
  obtain ⟨J,h⟩ := hf
  let F := J + pull (innerₛₗ ℂ) L.toLinearMap
  have he (x : E) : F x x = ↑((p x)^2 + ‖L x‖^2) := by
    change J x x + ⟪L x,L x⟫_ℂ = _
    rw [h,inner_self_eq_norm_sq_to_K,Complex.ofReal_add,Complex.ofReal_pow,Complex.ofReal_pow]
    rfl
  have hn (x) : Nonnegative (F x x) := by
    rw [he]
    exact ⟨add_nonneg (sq_nonneg _) (sq_nonneg _),rfl⟩
  have ha (x) : gauge hn x = Real.sqrt ((p x)^2 + ‖L x‖^2) := by
    rw [gauge_value,he,Complex.ofReal_re]
  refine ⟨gauge hn,?_,⟨F,gauge_square hn⟩,fun x hx ↦ ?_⟩
  · rw [show ⇑(gauge hn) = _ from funext ha]
    exact ((hp.pow _).add (L.continuous.norm.pow _)).sqrt
  have hz := Complex.ofReal_injective ((he x).symm.trans (gauge_square hn x))
  rw [hx] at hz
  exact ⟨by nlinarith [sq_nonneg ‖L x‖], norm_eq_zero.mp (by nlinarith [sq_nonneg (p x)])⟩

theorem separating_norm (a : CasselmanWallach d π) :
    ∃ p : BMSZ.Howe.Scale.Controlled π, HasForm p.p ∧ ∀ x, p.p x = 0 → x = 0 := by
  have := a.poly
  have := a.separated
  have := BMSZ.Analysis.SectionTen.Moment.separating (X := E)
  let S := {N | ∃ p : BMSZ.Howe.Scale.Controlled π, HasForm p.p ∧ p.null = N}
  have hz : HasForm (0 : Seminorm ℂ E) := ⟨0,by intro x; simp⟩
  obtain ⟨r,hr,_⟩ := weighted_norm a.toSmoothModerate 0 continuous_const hz
  obtain ⟨N,⟨p,hp,rfl⟩,hm⟩ := a.chains.2.has_min S ⟨r.null,r,hr,rfl⟩
  refine ⟨p,hp,fun x hx ↦ ?_⟩
  by_contra hn
  obtain ⟨L,hL⟩ := SeparatingDual.exists_ne_zero (R := ℂ) hn
  obtain ⟨t,ht,hf,he⟩ := add_functional p.p p.cont hp L
  obtain ⟨q,hq,_,m,h⟩ := weighted_norm a.toSmoothModerate t ht hf
  have h₀ (y) (hy : q.p y = 0) : p.p y = 0 ∧ L y = 0 := by
    apply he
    simpa only [map_one,one_apply_eq_self] using h.detect (matrixWeight A) ht a.strong y hy 1
  have hl : q.null ≤ p.null := fun y hy ↦ (h₀ y hy).1
  have eq := hl.eq_or_lt.resolve_right (hm _ ⟨q,hq,rfl⟩)
  exact hL (h₀ x (show x ∈ q.null.val from eq.symm ▸
    (show x ∈ p.null.val from hx))).2

end SourceNorms
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
