import CombUnipotent.Analysis.IntegralTenDerived

/-! # Descent of the actual derivatives and the infinitesimal character -/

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
  [TopologicalSpace X] {t : G →* (X →L[ℂ] X)} {B : Form X}
variable {R : Type*} [Ring R] [Algebra ℂ R] {d : R →ₐ[ℂ] Module.End ℂ X}
variable {Z : Type*} {ι : Z → R} {χ : Z → ℂ}

theorem Derived.subquotient [IsTopologicalAddGroup X] [PolynormableSpace ℂ X]
    (h : Derived t d) (hs : Stable t d) (M S : Invariant t) :
    Derived (onLayer M S) (action hs M S) := by
  unfold Derived at h ⊢
  apply top_unique
  conv_lhs => rw [← h]
  apply Algebra.adjoin_mono
  rintro r ⟨a,ha⟩
  refine ⟨a,fun y L ↦ ?_⟩
  obtain ⟨x,rfl⟩ := (over M S).mkQ_surjective y
  obtain ⟨f,hf⟩ := StrongDual.exists_extension M.val (L.comp (over M S).mkQL)
  have he (u : ℝ) :
      f (t (a u) x.val) = L (onLayer M S (a u) ((over M S).mkQ x)) :=
    hf (restricted t M.val M.prop.2 (a u) x)
  have he' : f (d r x.val) = L (action hs M S r ((over M S).mkQ x)) := hf (onSub hs M r x)
  simpa only [he,he'] using ha x.val f

/-- The action of the central elements indexed by Z agrees with χ. -/
def Infinitesimal (d : R →ₐ[ℂ] Module.End ℂ X) (ι : Z → R) (χ : Z → ℂ) : Prop :=
  ∀ z x, d (ι z) x = χ z • x

def annihilator (d : R →ₐ[ℂ] Module.End ℂ X) : Set R :=
  {r | ∀ x, d r x = 0}

theorem Infinitesimal.subquotient (h : Infinitesimal d ι χ) (hs : Stable t d)
    (M S : Invariant t) : Infinitesimal (action hs M S) ι χ := by
  intro z x
  obtain ⟨y,rfl⟩ := (over M S).mkQ_surjective x
  have he : onSub hs M (ι z) y = χ z • y := Subtype.ext (h z y.val)
  rw [action_mk,he,map_smul]

theorem annihilator_subquotient (hs : Stable t d) (M S : Invariant t) {r : R} :
    r ∈ annihilator (action hs M S) ↔ ∀ x ∈ M.val, d r x ∈ S.val := by
  constructor
  · intro h x hx
    have hi := h ((over M S).mkQ ⟨x,hx⟩)
    rw [action_mk] at hi
    have hl : onSub hs M r ⟨x,hx⟩ ∈ over M S :=
      (Submodule.Quotient.mk_eq_zero _).mp hi
    exact hl
  · intro h x
    obtain ⟨y,rfl⟩ := (over M S).mkQ_surjective x
    rw [action_mk]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (h _ y.prop)

end InductionStep

end BMSZ.Analysis.SectionTen
