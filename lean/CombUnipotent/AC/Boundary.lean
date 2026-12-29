import CombUnipotent.AC.Closure
import CombUnipotent.AC.Degenerate

/-! # Passing from the rank statements to the orbit closures of JAMS §8.3 -/

noncomputable section

namespace BMSZ.AC

open Module Orbit Orbit.Levi Analysis.SectionTen.Moment
open ClassicalSpace ClassicalSpace.PolarOrbit

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ W] [FiniteDimensional ℂ V]
  {P : ClassicalSpace W} {Q : ClassicalSpace V} {xs : DualPart}

/-- Dominance via all five skew lines for either form sign. -/
theorem closure_order (P : ClassicalSpace W) (xs : DualPart) : ClosureOrder P xs :=
  Rows.closure_of_degenerations (Rows.degenerations P)

theorem closure_eq (ht : (shape P xs).Nonempty) :
    shapeClosure P xs = rankLocus P xs :=
  Set.Subset.antisymm (closure_rank P xs) (closure_order P xs ht)

theorem descent_nonempty (hd : P.IsHoweDual Q)
    (h : DualPart.RegularDescent xs (finrank ℂ V)) (ht : (shape P xs).Nonempty) :
    (shape Q (DualPart.momentDescent xs (finrank ℂ V))).Nonempty := by
  obtain ⟨f,hf,_⟩ := joint_orbit hd h ht
  exact ⟨_,hf.2⟩

/-- The full set equality in Lemma 8.7 on the entire Hom space. -/
theorem lemma_8_7
    (hd : P.IsHoweDual Q) (h : DualPart.RegularDescent xs (finrank ℂ V))
    (ht : (shape P xs).Nonempty) :
    P.momentLeft Q '' (P.momentRight Q ⁻¹'
      shapeClosure Q (DualPart.momentDescent xs (finrank ℂ V))) = shapeClosure P xs := by
  obtain ⟨x,hx⟩ := ht
  have he := hx.2 0
  rw [Orbit.rank_zero,List.drop_zero] at he
  rw [closure_eq (descent_nonempty hd h ⟨x,hx⟩),closure_eq (P := P) ⟨x,hx⟩]
  exact rank_image hd h he.symm

/-- The complement in the whole Lie algebra of the boundary of the target orbit.
Only values of the left moment map are tested. -/
def away (P : ClassicalSpace W) (xs : DualPart) :=
  (shapeClosure P xs \ shape P xs)ᶜ

/-- The boundary equality in Lemma 8.9 needs only the target degeneration.
The source is used in the direction given by minors. -/
theorem lemma_8_9 (hd : P.IsHoweDual Q)
    (h : DualPart.RegularDescent xs (finrank ℂ V)) (ht : (shape P xs).Nonempty) :
    joint P Q xs = (P.momentLeft Q ⁻¹' away P xs) ∩
      (P.momentRight Q ⁻¹' shapeClosure Q (DualPart.momentDescent xs (finrank ℂ V))) := by
  let := Zariski.topology (Module.End ℂ V)
  ext f
  constructor
  · rintro ⟨hx,hy⟩
    exact ⟨fun hbad ↦ hbad.2 hx,subset_closure hy⟩
  rintro ⟨ha,hb⟩
  have hr := (closure_rank Q _ hb).2
  obtain ⟨x,hx⟩ := ht
  have he := hx.2 0
  rw [Orbit.rank_zero,List.drop_zero] at he
  have hl : P.momentLeft Q f ∈ shapeClosure P xs := by
    rw [closure_eq ⟨x,hx⟩]
    exact ⟨left_skew hd f,Below.transfer (P.bilAdjoint Q f) f h he.symm hr⟩
  have hm : P.momentLeft Q f ∈ shape P xs := by
    by_contra hn
    exact ha ⟨hl,hn⟩
  exact (joint_iff hd h).mpr ⟨hm,(P.range_nondegenerate_iff Q f).mpr
    (full_image hd h hm.2 hr)⟩

end BMSZ.AC
