import CombUnipotent.Analysis.IntegralTenFiniteSymbols

/-! # Noetherianity with redundant polynomial coordinates -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

universe u
namespace InductionStep
open BMSZ.Analysis.Positive
open scoped ComplexConjugate

variable {G : Type*} [Group G] {X : Type*} [AddCommGroup X] [Module ℂ X]
  {V J : Type*} [AddCommGroup V] [Module ℂ V] {F : Layers V X}

theorem finite_algebra (h : (Submodule.span ℂ (Set.range F.act)).FG) :
    ∃ A : Subalgebra ℂ (Poly V), IsNoetherianRing A ∧
      ∀ p : Poly V, ∃ q : A, ∀ x : F.Gr, q.val • x = p • x := by
  obtain ⟨s,hs,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp h
  choose l hl using fun a : s ↦ hs a.prop
  let w (a : s) := MvPolynomial.X (R := ℂ) (l a)
  let A := Algebra.adjoin ℂ (Set.range w)
  have ha (a : Coordinate V) : Uses F A (F.act a) := by
    have hx := Submodule.subset_span (R := ℂ) (Set.mem_range_self (f := F.act) a)
    rw [he] at hx
    refine uses_span ?_ hx
    intro f hf
    let y : s := ⟨f,hf⟩
    have hx' : f = F.act (l y) := (hl y).symm
    rw [hx']
    exact ⟨w y,Algebra.subset_adjoin (Set.mem_range_self y),fun n x ↦
      ⟨F.step _ n _ x.prop,F.term_act _ _ _⟩⟩
  have : Algebra.FiniteType ℂ A := Algebra.FiniteType.adjoin_of_finite (Set.finite_range w)
  refine ⟨A,Algebra.FiniteType.isNoetherianRing ℂ A,fun p ↦ ?_⟩
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨algebraMap ℂ A c,fun _ ↦ rfl⟩
  | add p q hp hq =>
    obtain ⟨r,hr⟩ := hp
    obtain ⟨s,hs⟩ := hq
    refine ⟨r+s,fun x ↦ ?_⟩
    change (r.val+s.val) • x = _
    rw [add_smul,add_smul,hr,hs]
  | mul_X p a hp =>
    obtain ⟨r,hr⟩ := hp
    obtain ⟨u,hu,he⟩ := uses_symbol (ha a)
    refine ⟨r * ⟨u,hu⟩,fun x ↦ ?_⟩
    change (r.val*u) • x = _
    rw [mul_smul,mul_smul,hr,he]

variable [TopologicalSpace X] {t : G →* (X →L[ℂ] X)}
  {K : Type*} [Group K] {i : K →* G} {P : Paths V G J} [Fintype J]

theorem graded_noetherian (h : Layers.Good P i t F) : IsNoetherian (Poly V) F.Gr := by
  obtain ⟨A,hA,hq⟩ := finite_algebra (finite_directions h)
  have := h.good
  obtain ⟨n,v,hv⟩ := Module.Finite.exists_fin (R := Poly V) (M := F.Gr)
  have : Module.Finite A F.Gr := by
    refine ⟨Submodule.FG.of_le (Submodule.fg_span (R := A) (Set.finite_range v)) ?_⟩
    intro x hx'
    clear hx'
    have hx : x ∈ Submodule.span (Poly V) (Set.range v) := hv.symm ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span hy
    | zero => exact Submodule.zero_mem _
    | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
    | smul a y _ hy =>
      obtain ⟨q,hq⟩ := hq a
      rw [← hq y]
      exact Submodule.smul_mem _ q hy
  exact isNoetherian_of_tower A (inferInstance : IsNoetherian A F.Gr)

end InductionStep

end BMSZ.Analysis.SectionTen
