import CombUnipotent.Analysis.IntegralCycleFamilyLowerRallis

/-! # A valid finite graded sum has the sum of the individual classes -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open InductionStep BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open MeasureTheory QuotientDual Symplectic PolynomialImage Heisenberg
open scoped Classical Fibres
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

namespace Weak

section

variable {R K B I : Type} [CommRing R] [AddCommGroup B] [PartialOrder B]
  {M : I → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
  (C : Moment.Associated.{0} R K B)
  (u : ∀ i, K → M i →+ M i)

/-- Additivity on a finite direct sum, expressed by projections. The
joint kernel is zero and each summand lifts with all other coordinates
zero. These conditions also hold on the kernel of any one projection. -/
theorem value_sum (s : Finset I) {N : Type} [AddCommGroup N] [Module R N]
    {t : K → N →+ N} (ht : C.valid t) (p : ∀ i, N →ₗ[R] M i)
    (he : ∀ i k x, p i (t k x) = u i k (p i x))
    (hz : ∀ x, (∀ i ∈ s, p i x = 0) → x = 0)
    (hs : ∀ i ∈ s, ∀ y, ∃ x, p i x = y ∧ ∀ j ∈ s, j ≠ i → p j x = 0) :
    C.value t = ∑ i ∈ s, C.value (u i) := by
  induction s using Finset.induction_on generalizing N with
  | empty =>
    have h (x : N) : x = 0 := hz x (by simp)
    have : Subsingleton N := ⟨fun x y ↦ (h x).trans (h y).symm⟩
    rw [Finset.sum_empty]
    exact (C.zero t).2
  | @insert i s hi ih =>
    have hker : Stable t (p i).ker := by
      intro k x hx
      rw [LinearMap.mem_ker,he,LinearMap.mem_ker.mp hx,map_zero]
    have hp : Function.Surjective (p i) := by
      intro y
      obtain ⟨x,hx,_⟩ := hs i (Finset.mem_insert_self _ _) y
      exact ⟨x,hx⟩
    obtain ⟨hv,_,h⟩ := C.short (v := hker.restrict) (p i).ker.subtype (p i)
      Subtype.val_injective hp (Submodule.range_subtype _) (fun _ _ ↦ rfl) (he i) ht
    rw [Finset.sum_insert hi,h,add_comm]
    congr 1
    refine ih hv (fun j ↦ (p j).comp (p i).ker.subtype)
      (fun j k x ↦ he j k x.val) ?_ ?_
    · intro x hx
      apply Subtype.ext
      apply hz
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact x.prop
      exact hx j hj
    intro j hj y
    obtain ⟨x,hx,hy⟩ := hs j (Finset.mem_insert_of_mem hj) y
    have h₀ := hy i (Finset.mem_insert_self _ _) (fun e ↦ hi (e.symm ▸ hj))
    exact ⟨⟨x,h₀⟩,hx,fun l hl ↦ hy l (Finset.mem_insert_of_mem hl)⟩

end

end Weak

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
