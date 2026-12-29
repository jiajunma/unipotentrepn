import CombUnipotent.AC.PBWEvaluation
import CombUnipotent.AC.SliceSupport
import CombUnipotent.AC.SymbolSlice

/-! # The annihilator symbols vanish on the graded support -/

noncomputable section
namespace BMSZ.AC.Symbols
open Module Orbit Orbit.Levi Analysis.SectionTen.Moment Fock
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Counting.Continuation
open scoped Classical

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
  {X : Type} [AddCommGroup X] [Module ℂ X] {M : HC s X} {F : Layers V X}
attribute [local instance 2000] LieRing.ofAssociativeRing
open BMSZ.Theory.MixedBound UniversalEnvelopingAlgebra
variable [FiniteDimensional ℂ V]

open BMSZ.Theory.Annihilator BMSZ.Analysis.SectionTen.InductionStep
variable (hF : Good F M.K) (ha : ∀ u, F.act u = M.D (HC.direction Q u))

include hF ha

theorem annihilator_term {k : ℕ} (y : F.space (k+1))
    {p : Poly (pbw Q).V}
    (hp : p • identity_symbol (pbw Q) ∈ graded_ideal (pbw Q) M.fibre.ann.asIdeal) :
    MvPolynomial.rename (index Q) p • F.term (k+1) y = 0 := by
  let h := shifted hF ha y.prop
  have he := h.polynomial (index Q) (shifted_act hF ha y.prop) p (identity_symbol (pbw Q))
  have hi : h.graded (identity_symbol (pbw Q)) = F.term (k+1) y := shifted_unit hF ha y.prop
  rw [hi] at he
  rw [← he]
  let S := filtration (pbw Q)
  let I := M.fibre.ann.asIdeal.restrictScalars ℂ
  change p • identity_symbol (pbw Q) ∈ firstTerms S I at hp
  obtain ⟨z,hz,he⟩ := hp
  rw [← he]
  exact h.kills (U := I) (fun w hw ↦ mem.mp (show w ∈ M.fibre.ann from hw) y.val) z hz

theorem annihilator_symbol {p : Poly (pbw Q).V}
    (hp : p • identity_symbol (pbw Q) ∈ graded_ideal (pbw Q) M.fibre.ann.asIdeal) :
    MvPolynomial.rename (index Q) p ∈ Module.annihilator (Poly V) F.Gr := by
  apply Module.mem_annihilator.mpr
  intro z
  refine BMSZ.AC.by_terms (F := F)
    (P := fun z ↦ MvPolynomial.rename (index Q) p • z = 0) (smul_zero _) ?_ ?_ z
  · intro x y hx hy
    rw [smul_add,hx,hy,add_zero]
  rintro (_|k) y
  · have hy : y = 0 := by
      apply Subtype.ext
      have he : y.val ∈ (⊥ : Submodule ℂ X) := (le_of_eq F.start) y.prop
      rw [Submodule.mem_bot] at he
      exact he
    rw [hy,map_zero,smul_zero]
  exact annihilator_term hF ha y hp

/-- Vogan 8.4(a), directly for the full two-sided annihilator. -/
theorem support_subset :
    tracePoint Q '' support Q F.Gr ⊆ (AV.enveloping (matrixLie Q)).av M.fibre := by
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨point Q x,restrict_point Q x,fun p hp ↦ ?_⟩
  have h := hx.2 _ (annihilator_symbol hF ha hp)
  rw [ev,MvPolynomial.eval_rename] at h
  have e : (fun u : Coordinate V ↦ u x) ∘ index Q =
      ⇑((point Q x).comp (coordinates (pbw Q)).choose) :=
    funext fun i ↦ (index_point hx.1 i).symm
  rw [e] at h
  exact h

theorem of_bounded {xs : DualPart} (hm : M.bounded xs) :
    support Q F.Gr ⊆ shapeClosure Q xs := by
  intro x hx
  obtain ⟨y,hy,he⟩ := hm (support_subset hF ha ⟨x,hx,rfl⟩)
  exact (trace_inj (closure_rank Q xs hy).1 hx.1.1 he) ▸ hy

end BMSZ.AC.Symbols
