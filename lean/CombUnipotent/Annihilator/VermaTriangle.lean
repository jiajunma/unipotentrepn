import CombUnipotent.Annihilator.FirstFactor

/-! # Unitriangularity from weight spaces and central separation -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D}

theorem finite_ranking {I : Type} [Finite I] (f : I → ℝ) :
    ∃ r : I → ℕ, ∀ i j, f j < f i → r i < r j := by
  let : Fintype I := Fintype.ofFinite _
  let S (i : I) := Finset.univ.filter fun k ↦ f i < f k
  refine ⟨fun i ↦ (S i).card,fun i j h ↦ Finset.card_lt_card ⟨?_,?_⟩⟩
  · exact fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      h.trans (Finset.mem_filter.mp hk).2⟩
  intro hs
  have hi := hs (show i ∈ S j from Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  exact lt_irrefl _ (Finset.mem_filter.mp hi).2

namespace Standards
variable {R : B.Roots} {I : Type} {Y : HighestLabels B I} (Z : Standards R Y)

theorem orbit_of_factor (hc : CentreTheorem R) (ν μ : B.Weight)
    (hi : Z.label μ ∈ Z.factors ν) : ∃ u : R.weyl, u.val ν = μ := by
  let c := hc.system
  apply (hc.2 c ν μ).mp
  exact (Z.factor c _ _ hi).unique (generalized_of_over (Z.head c μ)) (Y.simple _).1

/-- In fact regularity is unnecessary for this ordering of the multiset. -/
theorem ordered_factors (h : R.Lowered) (d : R.PositiveDirection) (hc : CentreTheorem R)
    (all : Function.Surjective Z.label) [Finite R.weyl] (ν : B.Weight) :
    ∃ r : R.weyl → ℕ, ∀ w : R.weyl,
      ∃ l : List I, (Z.factors (w.val ν)).Perm (Z.label (w.val ν) :: l) ∧
        ∀ i ∈ l, ∃ u : R.weyl, r w < r u ∧ Z.label (u.val ν) = i := by
  obtain ⟨H,he⟩ := d
  obtain ⟨r,hr⟩ := finite_ranking (fun w : R.weyl ↦ (w.val ν H).re)
  refine ⟨r,fun w ↦ ?_⟩
  obtain ⟨l,hl,hn⟩ := Z.first_factor h ⟨H,he⟩ all (w.val ν)
  refine ⟨l,hl,fun i hi ↦ ?_⟩
  obtain ⟨μ,rfl⟩ := all i
  have hm := hl.mem_iff.mpr (List.mem_cons_of_mem _ hi)
  obtain ⟨u,hu⟩ := Z.orbit_of_factor hc _ _ hm
  obtain ⟨m,hf⟩ := Z.label_le h _ _ hm
  have hnz : m ≠ 0 := by
    intro hz
    rw [hz,R.total_zero,sub_eq_zero] at hf
    exact hn (by rwa [hf])
  refine ⟨u*w,hr _ _ ?_,congrArg Z.label hu⟩
  have hp := R.total_pos H he m hnz
  rw [← hf,LinearMap.sub_apply,Complex.sub_re,sub_pos] at hp
  change (u.val (w.val ν) H).re < (w.val ν H).re
  rwa [hu]

theorem triangular_of_lowered (h : R.Lowered) (g : RootGeometry R) (c : CentreTheorem R)
    (all : Function.Surjective Z.label) : Z.Triangular := by
  have := g.finite
  exact fun ν _ ↦ Z.ordered_factors h (R.positive_of_geometry g) c all ν

end Standards
end BMSZ.Counting.Continuation.AV
