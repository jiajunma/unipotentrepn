import CombUnipotent.Howe.ModerateFinite

/-!
# Compact control of every first derivative

The family used to normalize a counterexample contains finitely
many central powers and all their first derivatives. The central
polynomial closes the last step, even for a repeated root.
-/

noncomputable section
namespace BMSZ.Howe.Moderate
open Analysis Analysis.Polar.Lie Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment
open Analysis.Positive Analysis.QuotientDual Analysis.OpenCell Analysis.OpenCell.Compact
open Theory.GoodIntegral.Generation Theory.GoodOscillator
open Sobolev Filter Topology
open scoped Classical InnerProductSpace ComplexConjugate
open Polynomial

variable {E I B : Type} [AddCommGroup E] [Module ℂ E] [Fintype I] [Fintype B]
  {p : Seminorm ℂ E} {J : Form E} {K : I → Module.End ℂ E}
  {P : B → Module.End ℂ E} {T : Module.End ℂ E}
variable {Z : Type} {l : Filter Z} {x y : Z → E}

def firstOperator (K : I → Module.End ℂ E) (P : B → Module.End ℂ E) :
    Option (I ⊕ B) → Module.End ℂ E
  | none => 1
  | some (.inl i) => K i
  | some (.inr k) => P k

def family (K : I → Module.End ℂ E) (P : B → Module.End ℂ E) (T : Module.End ℂ E)
    (n : ℕ) (a : Fin n × Option (I ⊕ B)) : Module.End ℂ E :=
  firstOperator K P a.2 * T^a.1.val

namespace Axes

omit [Fintype I] [Fintype B] in
theorem first_of_family {n : ℕ}
    (h : ∀ i, Limited p l (fun z ↦ family K P T n i (x z))) (j : ℕ) (hj : j < n) :
    First K P p l (fun z ↦ (T^j) (x z)) :=
  ⟨h (⟨j,hj⟩,none),fun i ↦ h (⟨j,hj⟩,some (.inl i)),fun k ↦ h (⟨j,hj⟩,some (.inr k))⟩

variable (a : Axes p J K P T)
include a

theorem powers {n : ℕ}
    (hv : Vanishes K p l x)
    (h : ∀ j < n, First K P p l (fun z ↦ (T^j) (x z))) (j : ℕ) (hj : j < n) :
    Vanishes K p l (fun z ↦ (T^j) (x z)) := by
  induction j with
  | zero => simpa only [pow_zero,one_apply_eq_self] using hv
  | succ j ih =>
    have ht := h _ hj
    rw [pow_succ'] at ht ⊢
    exact a.propagate (ih (by omega)) ht

theorem family_small {r : ℂ[X]} (hr : r.Monic) (he : aeval T r = 0)
    (hv : Vanishes K p l x)
    (h : ∀ i, Limited p l (fun z ↦ family K P T r.natDegree i (x z))) :
    ∀ i, SmallAt p l (fun z ↦ family K P T r.natDegree i (x z)) := by
  rintro ⟨⟨j,hj⟩,i⟩
  have hf := first_of_family h
  have hw := a.powers hv hf j hj
  rcases i with _ | (i | k)
  · exact hw []
  · exact hw [i]
  have hb : Limited p l (fun z ↦ (T^(j+1)) (x z)) := by
    rcases (show j+1 ≤ r.natDegree from hj).eq_or_lt with e|e
    · rw [e]
      exact next_power hr he (fun m hm ↦ (hf m hm).base)
    exact (hf _ e).base
  rw [pow_succ'] at hb
  exact a.split_word hw hb [] k

theorem first_control [TopologicalSpace E]
    (hp : ∃ r : ℂ[X], r.Monic ∧ aeval T r = 0)
    (R : List I → E →L[ℂ] E) (hR : ∀ w x, R w x = run K w x) (k : B) :
    Dominated (fun U ↦ U ∈ Set.range R) p (fun x ↦ p (P k x)) := by
  obtain ⟨r,hn,hr,he⟩ := positive_degree hp
  have h := finite_control p R (family K P T r.natDegree) (by
    intro Z l x hv ht
    apply a.family_small hr he _ ht
    intro w
    simpa only [hR] using hv w) (⟨0,hn⟩,some (.inr k))
  simpa only [family,firstOperator,pow_zero,mul_one] using h

end Axes
end BMSZ.Howe.Moderate
