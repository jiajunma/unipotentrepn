import CombUnipotent.Cartans.RealParameterProjection

/-!
# Universal matrices on a central character block

A projective functor on modules with a fixed central character is the image of an
idempotent on a finite tensor product. Lift its entries from the central quotient
to the enveloping algebra. The lifts need only be idempotent after evaluation.
The vanishing test below uses the actual differentiated actions and finite series.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Module Wall BMSZ.Theory.Annihilator
open scoped Classical

variable {R I V : Type} [Ring R] [Algebra ℂ R] [AddCommGroup V] [Module ℂ V]

/-- Entry representatives for the tensor projector, with one fixed finite tensor basis. -/
structure MatrixLift (R : Type) where
  n : ℕ
  entry : Fin n → Fin n → R

namespace MatrixLift

variable (p : MatrixLift R) (M : Fibre R)

/-- Evaluate the same matrix on any module. -/
def act (v : Fin p.n → M.V) (i : Fin p.n) : M.V :=
  ∑ j, M.d (p.entry i j) (v j)

def kills : Prop := ∀ v, p.act M v = 0

/-- Testing the elementary columns recovers exactly the two-sided annihilator test. -/
theorem kills_iff : p.kills M ↔ ∀ i j, p.entry i j ∈ M.ann := by
  constructor
  · intro h i j
    apply mem.mpr
    intro x
    have e := congrFun (h (Pi.single j x)) i
    simpa [act, Pi.single_apply, apply_ite] using e
  · intro h v
    funext i
    exact Finset.sum_eq_zero fun j _ ↦ mem.mp (h i j) _

theorem monotone {M N : Fibre R} (hle : M.ann ≤ N.ann) (h : p.kills M) : p.kills N :=
  (p.kills_iff N).mpr fun i j ↦ hle ((p.kills_iff M).mp h i j)

theorem congr {M N : Fibre R} (e : M.ann = N.ann) : p.kills M ↔ p.kills N :=
  ⟨p.monotone e.le, p.monotone e.ge⟩

/-- A projected tensor with its image and composition series at the output point.
The equality in the complex Grothendieck group is recorded before any zero test. -/
structure Value (A : I → Fibre R) (b : Basis I ℂ V) (x : V) where
  idem : ∀ v, p.act M (p.act M v) = p.act M v
  image : Fibre R
  inc : image.V →ₗ[ℂ] (Fin p.n → M.V)
  inj : Function.Injective inc
  range_eq : Set.range inc = Set.range (p.act M)
  factors : List I
  series : Series image A ⊤ factors
  live : ∀ i ∈ factors, Nontrivial (A i).V
  formula : x = (factors.map b).sum

namespace Value

variable {p M} {A : I → Fibre R} {b : Basis I ℂ V} {x : V}
  (t : p.Value M A b x)

include t

theorem coefficient (i : I) : b.repr x i = (t.factors.count i : ℂ) := by
  conv_lhs => rw [t.formula, counted]

theorem empty_iff : x = 0 ↔ t.factors = [] := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ hn
    have he := t.coefficient i
    conv_lhs at he => rw [h, map_zero, zero_apply]
    exact (Nat.ne_of_gt (List.count_pos_iff.mpr hi)) (Nat.cast_eq_zero.mp he.symm)
  · intro h
    simp [t.formula,h]

theorem zero_iff : x = 0 ↔ p.kills M := by
  rw [t.empty_iff]
  constructor
  · intro h v
    have f := t.series
    rw [h] at f
    have ho : (1 : R) ∈ t.image.ann :=
      f.layers.ann (TwoSidedIdeal.subset_span (by simp))
    obtain ⟨u,hu⟩ := t.range_eq.symm.subset (Set.mem_range_self v)
    have e := mem.mp ho u
    rw [map_one] at e
    change u = 0 at e
    rw [← hu,e,map_zero]
  · intro h
    by_contra hn
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ hn
    have ho : (1 : R) ∈ t.image.ann := by
      apply mem.mpr
      intro x
      obtain ⟨v,hv⟩ := t.range_eq.subset (Set.mem_range_self x)
      rw [map_one]
      exact t.inj (hv.symm.trans ((h v).trans (map_zero t.inc).symm))
    have h₁ := t.series.lower i hi ho
    obtain ⟨y,hy⟩ := @exists_ne _ (t.live i hi) (0 : (A i).V)
    have he := mem.mp h₁ y
    rw [map_one] at he
    exact hy he

/-- Vanishing passes from a highest weight simple to any module with the same
annihilator, even when the real simple is reducible after forgetting the group. -/
theorem transfer {J W : Type} [AddCommGroup W] [Module ℂ W]
    {N : Fibre R} {B : J → Fibre R} {c : Basis J ℂ W} {y : W}
    (u : p.Value N B c y) (e : M.ann = N.ann) : x = 0 ↔ y = 0 :=
  t.zero_iff.trans ((p.congr e).trans u.zero_iff.symm)

end Value
end MatrixLift

end BMSZ.Counting.Continuation.AV
