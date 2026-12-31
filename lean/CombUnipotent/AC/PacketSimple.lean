import CombUnipotent.AC.PacketObjects

noncomputable section
namespace BMSZ.AC.PacketDescent
open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre.Regular
open Construction DualPart
open scoped Classical
attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
variable {M N P : Pair s}

/-- An isomorphism of full pairs preserves simplicity. -/
theorem simple_of_same (h : Same M N) (hm : M.action.Irreducible) : N.action.Irreducible := by
  rcases h with ⟨e, he⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨x, y, hxy⟩ := hm.1.exists_pair_ne
    constructor
    refine ⟨e x, e y, ?_⟩
    intro hxy'
    exact hxy (e.injective hxy')
  · intro U hU
    have hU' : M.action.Invariant (U.comap e.toLinearMap) := he.comap hU
    rcases hm.2 _ hU' with h0 | h1
    · left
      apply le_antisymm
      · intro y hy
        obtain ⟨x, hx⟩ := e.surjective y
        have hxU : x ∈ U.comap e.toLinearMap := by
          change e x ∈ U
          rw [hx]
          exact hy
        rw [h0] at hxU
        have hx0 : x = 0 := by
          simpa using hxU
        have hy0 : y = 0 := by
          calc
            y = e x := hx.symm
            _ = e 0 := by rw [hx0]
            _ = 0 := e.map_zero
        simp [hy0]
      · exact bot_le
    · right
      apply le_antisymm
      · exact le_top
      · intro y hy
        obtain ⟨x, hx⟩ := e.surjective y
        have hxU : x ∈ U.comap e.toLinearMap := by
          rw [h1]
          simp
        change e x ∈ U at hxU
        rw [hx] at hxU
        exact hxU

end BMSZ.AC.PacketDescent
