import CombUnipotent.Analysis.IntegralTenKernel

/-! # Finitely many infinitesimal directions suffice for all the principal symbols -/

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

open Module

/-- A polynomial from the smaller algebra realizes the given degree-one operation. -/
def Uses (F : Layers V X) (A : Subalgebra ℂ (Poly V)) (f : Module.End ℂ X) : Prop :=
  ∃ p : Poly V, p ∈ A ∧ ∀ n (x : F.space n), ∃ hx : f x.val ∈ F.space (n+1),
    F.term (n+1) ⟨f x.val,hx⟩ = p • F.term n x

variable {A : Subalgebra ℂ (Poly V)}

theorem uses_span {s : Set (Module.End ℂ X)} (h : ∀ f ∈ s, Uses F A f)
    {f} (hf : f ∈ Submodule.span ℂ s) : Uses F A f := by
  induction hf using Submodule.span_induction with
  | mem g hg => exact h g hg
  | zero =>
    refine ⟨0,A.zero_mem,fun n x ↦ ⟨(F.space (n+1)).zero_mem,?_⟩⟩
    change F.term (n+1) 0 = _
    rw [map_zero,zero_smul]
  | add a b _ _ ha hb =>
    obtain ⟨p,hp,hu⟩ := ha
    obtain ⟨q,hq,hv⟩ := hb
    refine ⟨p+q,A.add_mem hp hq,fun n x ↦ ?_⟩
    obtain ⟨ha',he⟩ := hu n x
    obtain ⟨hb',he'⟩ := hv n x
    refine ⟨(F.space _).add_mem ha' hb',?_⟩
    change F.term (n+1) (⟨a x.val,ha'⟩ + ⟨b x.val,hb'⟩) = _
    rw [map_add,he,he',add_smul]
  | smul c a _ ha =>
    obtain ⟨p,hp,hu⟩ := ha
    refine ⟨c • p,A.smul_mem hp c,fun n x ↦ ?_⟩
    obtain ⟨ha',he⟩ := hu n x
    refine ⟨(F.space _).smul_mem c ha',?_⟩
    change F.term (n+1) (c • (⟨a x.val,ha'⟩ : F.space (n+1))) = _
    rw [map_smul,he,smul_assoc]

theorem uses_symbol {a : Coordinate V} (h : Uses F A (F.act a)) :
    ∃ p ∈ A, ∀ x : F.Gr, p • x = MvPolynomial.X (R := ℂ) a • x := by
  obtain ⟨p,hp,hu⟩ := h
  refine ⟨p,hp,fun x ↦ ?_⟩
  obtain ⟨z,rfl⟩ := F.lower.mkQ_surjective x
  obtain ⟨N,hN⟩ := z.prop.2
  rw [F.expand z N hN,Finset.smul_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  exact (hu n ⟨z.val n,z.prop.1 n⟩).choose_spec.symm.trans
    (F.term_act n ⟨z.val n,z.prop.1 n⟩ a)

variable [TopologicalSpace X] {t : G →* (X →L[ℂ] X)}
  {K : Type*} [Group K] {i : K →* G} {P : Paths V G J} [Fintype J]

theorem finite_directions (h : Layers.Good P i t F) :
    (Submodule.span ℂ (Set.range F.act)).FG := by
  obtain ⟨d,hd⟩ := h.differential
  refine (Submodule.fg_span (R := ℂ) (Set.finite_range d.atLine)).of_le ?_
  rw [← hd]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨a,rfl⟩
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self j))

end InductionStep

end BMSZ.Analysis.SectionTen
