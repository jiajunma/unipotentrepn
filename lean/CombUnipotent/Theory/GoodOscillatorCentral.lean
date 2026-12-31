import CombUnipotent.Theory.GoodOscillatorTransport

/-! # The full center from the Pfaffian extension already in the catalog -/

noncomputable section

namespace BMSZ.Theory.GoodOscillator
open Analysis Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Fock Analysis.SectionTen.Moment.Fock.Schrodinger
open Filter Topology
open scoped Classical InnerProductSpace

open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate
open Analysis.SectionTen Analysis.SectionTen.Moment
open GoodTower GoodCoinvariant GoodParameter
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.Heisenberg
open Analysis (CompletedTensor Model pureTensor)
open scoped ContDiff
open _root_.ACResult _root_.ILS Orbit.MYD
open GoodDifferential

variable {B Z : Type} [Ring B] [Algebra ℂ B] (F : Central.Extension B Z)

def invariant : Subalgebra ℂ (Subalgebra.center ℂ B) := Algebra.adjoin ℂ (Set.range F.inv)

theorem split_center (x : Subalgebra.center ℂ B) :
    ∃ a ∈ invariant F, ∃ b ∈ invariant F, x = a + b * F.w := by
  have hs : F.w * F.w ∈ invariant F := Algebra.subset_adjoin F.square
  have hx : x ∈ Algebra.adjoin ℂ (insert F.w (Set.range F.inv)) := by
    rw [F.generates]
    trivial
  let H := invariant F
  refine Algebra.adjoin_induction (motive := fun y _ ↦ ∃ a ∈ H, ∃ b ∈ H, y = a + b * F.w)
    ?_ ?_ ?_ ?_ hx
  · rintro y (rfl|⟨z,rfl⟩)
    · exact ⟨0,H.zero_mem,1,H.one_mem,by simp⟩
    exact ⟨F.inv z,Algebra.subset_adjoin (Set.mem_range_self _),0,H.zero_mem,by simp⟩
  · intro c
    exact ⟨_,H.algebraMap_mem c,0,H.zero_mem,by simp⟩
  · rintro _ _ _ _ ⟨a,ha,b,hb,rfl⟩ ⟨c,hc,d,hd,rfl⟩
    exact ⟨_,H.add_mem ha hc,_,H.add_mem hb hd,by ring⟩
  rintro _ _ _ _ ⟨a,ha,b,hb,rfl⟩ ⟨c,hc,d,hd,rfl⟩
  exact ⟨_,H.add_mem (H.mul_mem ha hc) (H.mul_mem (H.mul_mem hb hd) hs),
    _,H.add_mem (H.mul_mem ha hd) (H.mul_mem hb hc),by ring⟩

theorem invariant_fixed {x : Subalgebra.center ℂ B} (hx : x ∈ invariant F) :
    F.swap x.val = x.val := by
  refine Algebra.adjoin_induction (motive := fun y _ ↦ F.swap y.val = y.val) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨z,rfl⟩
    exact F.fixed z
  · intro c
    exact F.swap.commutes c
  · intro x y _ _ hx hy
    rw [Subalgebra.coe_add,map_add,hx,hy]
  intro x y _ _ hx hy
  rw [Subalgebra.coe_mul,map_mul,hx,hy]

theorem fixed_invariant {x : Subalgebra.center ℂ B} (hx : F.swap x.val = x.val) :
    x ∈ invariant F := by
  obtain ⟨a,ha,b,hb,rfl⟩ := split_center F x
  rw [Subalgebra.coe_add,Subalgebra.coe_mul,map_add,map_mul,
    invariant_fixed F ha,invariant_fixed F hb,F.negative,mul_neg] at hx
  have he : -(b.val * F.w.val) = b.val * F.w.val := add_left_cancel hx
  have hz : (2:ℂ) • (b.val * F.w.val) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp he.symm
  have hy : b * F.w = 0 := Subtype.ext ((smul_eq_zero.mp hz).resolve_left two_ne_zero)
  rwa [hy,add_zero]


variable {S : ClassicalGroup} {D : Directions S.G B} (v : Realization S D)
  (C : Center S.sig Z B)

/-- It is enough to index the invariant subalgebra and identify the diagram
automorphism as preserving the Lie subspace. -/
def full_center (hi : ∀ z, (F.inv z).val = C.incl z)
    (h : ∀ x ∈ invariant F, ∃ z, F.inv z = x)
    (hs : ∀ x ∈ v.tangent, F.swap x ∈ v.tangent) : v.FullCenter C where
  extra := {F.swap}
  preserves := by rintro _ rfl; exact hs
  identifies x := by
    constructor
    · rintro ⟨z,rfl⟩
      rw [← hi]
      refine ⟨fun y ↦ ?_,?_⟩
      · exact (Subalgebra.mem_center_iff.mp (F.inv z).prop y).symm
      rintro _ rfl
      exact F.fixed z
    rintro ⟨hcen,hx⟩
    let y : Subalgebra.center ℂ B := ⟨x,Subalgebra.mem_center_iff.mpr fun s ↦ (hcen s).eq.symm⟩
    obtain ⟨z,hz⟩ := h y (fixed_invariant F (hx F.swap rfl))
    exact ⟨z,(hi z).symm.trans (congrArg Subtype.val hz)⟩

end BMSZ.Theory.GoodOscillator
