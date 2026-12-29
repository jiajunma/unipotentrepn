import CombUnipotent.Analysis.NativeRallisReductiveAverage
import CombUnipotent.Analysis.NativeRallisSourceIncrease
import CombUnipotent.Analysis.NativeRallisSourceSeparating

/-! # Separating Hilbert norms dominate all the seminorms -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Reductive
open BMSZ.Howe.Scale BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.Moment
open BMSZ.Analysis.SectionTen.InductionStep Compact Filter Topology
open ClassicalGroup.RallisRange.SourceNorms
open BMSZ.Analysis.Positive MeasureTheory StarExact
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {n : ℕ}
  {G R : Type} [Group G] [TopologicalSpace G] [NormedRing R] [NormedAlgebra ℝ R]
  {c : Frame V n} {M : Model G R c} {K : Subgroup G} {d : Geometry M K}
  {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [T2Space E] [FirstCountableTopology E] [CompleteSpace E]
  {π : G →* (E →L[ℂ] E)}
  [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace K] [LocallyCompactSpace G]

theorem separating_norm (a : CW d π) :
    ∃ p : BMSZ.Howe.Scale.Controlled π, HasForm p.p ∧ ∀ x, p.p x = 0 → x = 0 := by
  have := BMSZ.Analysis.SectionTen.Moment.separating (X := E)
  let S := {N | ∃ p : BMSZ.Howe.Scale.Controlled π, HasForm p.p ∧ p.null = N}
  have hz : HasForm (0 : Seminorm ℂ E) := ⟨0,by intro x; simp⟩
  obtain ⟨r,hr,_⟩ := weighted_norm a 0 continuous_const hz
  obtain ⟨N,⟨p,hp,rfl⟩,hm⟩ := a.chains.2.has_min S ⟨r.null,r,hr,rfl⟩
  refine ⟨p,hp,fun x hx ↦ ?_⟩
  by_contra hn
  obtain ⟨L,hL⟩ := SeparatingDual.exists_ne_zero (R := ℂ) hn
  obtain ⟨t,ht,hf,he⟩ := add_functional p.p p.cont hp L
  obtain ⟨q,hq,_,m,h⟩ := weighted_norm a t ht hf
  have h₀ (y) (hy : q.p y = 0) : p.p y = 0 ∧ L y = 0 := by
    apply he
    simpa only [map_one,one_apply_eq_self] using h.detect (d.radius.weight (dg G)) ht a.strong y hy 1
  have hl : q.null ≤ p.null := fun y hy ↦ (h₀ y hy).1
  have eq := hl.eq_or_lt.resolve_right (hm _ ⟨q,hq,rfl⟩)
  exact hL (h₀ x (show x ∈ q.null.val from eq.symm ▸
    (show x ∈ p.null.val from hx))).2

variable [FiniteDimensional ℝ R]

omit [LocallyCompactSpace G] in
theorem cofinal_form (a : CW d π)
    (p : BMSZ.Howe.Scale.Controlled π) (hp : HasForm p.p) (hi : ∀ x, p.p x = 0 → x = 0)
    (q : Seminorm ℂ E) (hq : Continuous q) :
    ∃ r : BMSZ.Howe.Scale.Controlled π, HasForm r.p ∧
      ∃ C : ℝ, 0 < C ∧ ∀ x, q x ≤ C * r.p x := by
  have := BMSZ.Analysis.SectionTen.Moment.separating (X := E)
  refine cofinal (P := fun p ↦ HasForm p.p) a ?_ p hp hi q hq
  intro D hd t ht
  have h (i) : HasForm (first t.p D i) := by
    cases i with
    | none => exact ht
    | some i => exact ht.comp (D i).toLinearMap
  obtain ⟨r,hr,hb⟩ := HasForm.sum h
  obtain ⟨w,he,hw⟩ := increase M.chart a.strong hd t r hb
  exact ⟨w,show HasForm w.p from he.symm ▸ hr,hw⟩

theorem majorant (a : CW d π) (q : Seminorm ℂ E) (hq : Continuous q) :
    ∃ p : BMSZ.Howe.Scale.Controlled π, HasForm p.p ∧ ExactCost d π p.p ∧
      (∀ x, p.p x = 0 → x = 0) ∧ ∃ C : ℝ, 0 < C ∧ ∀ x, q x ≤ C * p.p x := by
  obtain ⟨t,ht,hi⟩ := separating_norm a
  obtain ⟨r,hr,C,hC,hb⟩ := cofinal_form a t ht hi (t.p ⊔ q) (t.cont.sup hq)
  obtain ⟨p,hp,he,L,hL,hl⟩ := improved_norm a r hr
  have h (x) : (t.p ⊔ q) x ≤ C * L * p.p x := (hb x).trans
    ((mul_le_mul_of_nonneg_left (hl x) hC.le).trans_eq (mul_assoc _ _ _).symm)
  refine ⟨p,hp,he,fun x hx ↦ hi _ ?_,C*L,mul_pos hC hL,fun x ↦
    ((show q ≤ t.p ⊔ q from le_sup_right) x).trans (h x)⟩
  have h' := ((show t.p ≤ t.p ⊔ q from le_sup_left) x).trans (h x)
  rw [hx,mul_zero] at h'
  exact le_antisymm h' (apply_nonneg _ _)

end BMSZ.Analysis.OpenCell.Reductive
