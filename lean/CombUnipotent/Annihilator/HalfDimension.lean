import CombUnipotent.Annihilator.NegativeWords

/-! # Half dimension of the cyclic support by commutators and the orbital slice -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D}


namespace Flag.Roots
variable (R : B.Roots) {M : Fibre D.U} {v : M.V} {ν : B.Weight}

theorem highest [L : AV.Lowering R]
    [Ht : AV.NegativeHeight R] (h : R.Generates ν M v) :
    ∃ Y : Highest D.pbw M, Y.v = v := by
  obtain ⟨c,hc⟩ := Ht.height
  exact ⟨⟨v,R.positive,R.lower,R.lower_mem,L.words ν M v h,c,hc⟩,rfl⟩

theorem lower_dimension [L : AV.Lowering R]
    [Ht : AV.NegativeHeight R]
    [C : AV.CyclicEstimate D.pbw] (h : R.Generates ν M v) :
    DualSpace.dim (D.pbw.av M) ≤ 2 * DualSpace.dim (D.pbw.cyclic M v) := by
  obtain ⟨Y,rfl⟩ := R.highest h
  rw [PBW.av,D.pbw.dim_variety,D.pbw.dimension_le]
  exact Y.growth (C.upper M Y.v)

theorem half_dimension [L : AV.Lowering R]
    [Ht : AV.NegativeHeight R]
    [C : AV.CyclicEstimate D.pbw]
    [A : AV.OrbitalSlices R] (h : R.Generates ν M v)
    (O : D.Orbit) (e : D.pbw.av M = O.variety) :
    DualSpace.dim (D.pbw.cyclic M v) = O.half := by
  obtain ⟨hd,_,hs⟩ := A.slices O
  apply le_antisymm
  · exact (DualSpace.dim_mono (R.cyclic_slice ν _ h.1 O e)).trans hs.le
  have he := R.lower_dimension h
  rw [e,← LieData.Orbit.dimension,hd] at he
  omega

theorem orbital_piece [L : AV.Lowering R]
    [Ht : AV.NegativeHeight R]
    [C : AV.CyclicEstimate D.pbw]
    [A : AV.OrbitalSlices R] (h : R.Generates ν M v)
    (O : D.Orbit) (e : D.pbw.av M = O.variety)
    (X : Set (Dual ℂ D.L)) (hx : X ⊆ D.pbw.cyclic M v)
    (hc : closure X = X) (hi : DualSpace.Irreducible X)
    (he : DualSpace.dim X = DualSpace.dim (D.pbw.cyclic M v)) : B.Orbital O X :=
  ⟨hx.trans (R.cyclic_slice ν _ h.1 O e),hc,hi,he.trans (R.half_dimension h O e)⟩

end Flag.Roots
end BMSZ.Counting.Continuation.AV
