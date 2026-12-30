import CombUnipotent.Theory.TypeAPacketLocal

/-! # Central characters and annihilators of the column submodules -/

noncomputable section

namespace BMSZ.Theory.TypeAPacket
open BMSZ.Orbit BMSZ.TypeA BMSZ.UnitaryFock
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.InductionStep
open scoped ComplexConjugate

open UnitaryLift GoodUnitary.Fair

namespace Frame
variable {G : Type} [Group G] {n : ℕ} {X Y : Action G} {F : Frame G n}

/-- Use a single type A matrix presentation for the entire family of characters. -/
def ofAlgebra {R : Type} [Ring R] [Algebra ℂ R]
    (e : R ≃ₐ[ℂ] Paper.JAMS.Family.linear.U n) (paths : Directions G R) (hc : Multiset ℤ → Character R)
    (cw : Set (Action G)) : Frame G n where
  R := R
  paths := paths
  hc := hc
  presentation := e
  cw := cw

theorem Regular.subaction (q : F.Regular X) (p : F.Regular Y)
    (hs : X.Simple) (hm : Occurs X Y) :
    Annihilator.ideal p.d ≤ Annihilator.ideal q.d := by
  obtain ⟨f,hi,hn⟩ := hm
  intro a ha
  apply Annihilator.mem.mpr
  intro x
  apply GoodUnitary.Fair.injective hs hi hn
  rw [q.intertwined p f hi,Annihilator.mem.mp ha,map_zero]

theorem Regular.central_of_subaction (q : F.Regular X) (p : F.Regular Y)
    (hs : X.Simple) (hm : Occurs X Y) {χ : Character F.R}
    (h : Infinitesimal p.d (Subalgebra.center ℂ F.R).val χ) :
    Infinitesimal q.d (Subalgebra.center ℂ F.R).val χ := by
  rw [← over_iff] at h ⊢
  exact fun z hz ↦ q.subaction p hs hm (h z hz)

end Frame

namespace UnitaryFamily
variable {C : UnitaryFamily} {F : Derived} {t : PUP}
  {X : Action (C.M.G t.group)} {o : Labels t}

/-- The central input can be computed on the whole retwisted derived
functor module. No irreducibility of that target is needed. -/
theorem column_restriction (d : (C.frame t.group).Differentiated)
    (hx : X ∈ (C.frame t.group).cw) (hs : X.Simple)
    (hm : Occurs X (Column (D := C.data) C.coordinates F t o))
    (p : (C.frame t.group).Regular (Column (D := C.data) C.coordinates F t o))
    (hc : Infinitesimal p.d (Subalgebra.center ℂ (C.frame t.group).R).val
      ((C.frame t.group).hc (translate t.group.1.toNat
        ((ordered t o).infinitesimal ((ordered t o).weight t.group.1))))) :
    ∃ q : (C.frame t.group).Regular X,
      Annihilator.ideal p.d ≤ Annihilator.ideal q.d ∧
      Infinitesimal q.d (Subalgebra.center ℂ (C.frame t.group).R).val
        ((C.frame t.group).hc (translate t.group.1.toNat
          ((ordered t o).infinitesimal ((ordered t o).weight t.group.1)))) := by
  obtain ⟨q⟩ := d X hx
  exact ⟨q,q.subaction p hs hm,q.central_of_subaction p hs hm hc⟩

end UnitaryFamily

end BMSZ.Theory.TypeAPacket
