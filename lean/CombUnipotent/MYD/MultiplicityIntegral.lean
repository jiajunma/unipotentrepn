import CombUnipotent.MYD.DescentSupport
import CombUnipotent.MYD.IntegralBranches
import CombUnipotent.MYD.FixedForm

/-! # Multiplicity freeness in the free abelian group

This is the condition used in Propositions 11.7 and 11.17. We require
unit coefficients and separation after forgetting every mark.
-/

noncomputable section
namespace BMSZ.Orbit.MYD
open BMSZ.Analysis SYD _root_.ILS _root_.ACResult
open scoped Classical
variable {v w : MarkedCycle} {x y : MarkedPoint}

/-- Unit coefficients and distinct underlying signed diagrams. -/
structure MultiplicityFree (v : MarkedCycle) : Prop where
  one : ∀ x ∈ v.support, v x = 1
  inj : Set.InjOn forgetPoint ↑v.support

/-- The two signed supports do not meet. -/
def Apart (v w : MarkedCycle) : Prop :=
  ∀ x ∈ v.support, ∀ y ∈ w.support, forgetPoint x ≠ forgetPoint y

theorem Apart.disjoint (h : Apart v w) : Disjoint v.support w.support :=
  Finset.disjoint_left.mpr fun x hx hy ↦ h x hx x hy rfl

theorem Apart.symm (h : Apart v w) : Apart w v :=
  fun _ hy _ hx ↦ (h _ hx _ hy).symm

theorem support_add_disjoint (h : Disjoint v.support w.support) :
    (v+w).support = v.support ∪ w.support := by
  apply Finset.Subset.antisymm Finsupp.support_add
  intro x hx
  rcases Finset.mem_union.mp hx with hx|hx
  · have he := (Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp h hx))
    simpa [Finsupp.mem_support_iff,he] using hx
  · have he := (Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp h.symm hx))
    simpa [Finsupp.mem_support_iff,he] using hx

theorem MultiplicityFree.realize {L : _root_.ACResult} (h : L.IsMultiplicityFree) :
    MultiplicityFree L.realize :=
  ⟨realize_one h, fun _ hx _ hy he ↦ support_inj h hx hy (congrArg Subtype.val he)⟩

theorem MultiplicityFree.zero : MultiplicityFree 0 := by
  constructor <;> simp

theorem MultiplicityFree.generator (E : ILS) : MultiplicityFree (MYD.generator E) := by
  constructor
  · simp [MYD.generator]
  · simp [MYD.generator]

theorem MultiplicityFree.add (hv : MultiplicityFree v) (hw : MultiplicityFree w)
    (h : Apart v w) : MultiplicityFree (v+w) := by
  constructor
  · intro x hx
    rw [support_add_disjoint h.disjoint] at hx
    rcases Finset.mem_union.mp hx with hx|hx
    · rw [add_apply,hv.one x hx,
        Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp h.disjoint hx),add_zero]
    · rw [add_apply,hw.one x hx,
        Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp h.disjoint.symm hx),zero_add]
  · rw [support_add_disjoint h.disjoint]
    intro x hx y hy he
    rcases Finset.mem_union.mp hx with hx|hx <;> rcases Finset.mem_union.mp hy with hy|hy
    · exact hv.inj hx hy he
    · exact (h x hx y hy he).elim
    · exact (h.symm x hx y hy he).elim
    · exact hw.inj hx hy he

theorem MultiplicityFree.parts (h : MultiplicityFree (v+w))
    (hd : Disjoint v.support w.support) :
    MultiplicityFree v ∧ MultiplicityFree w ∧ Apart v w := by
  have hx (x) (hx : x ∈ v.support) : x ∈ (v+w).support :=
    (support_add_disjoint hd).symm ▸ Finset.mem_union_left _ hx
  have hy (x) (hy : x ∈ w.support) : x ∈ (v+w).support :=
    (support_add_disjoint hd).symm ▸ Finset.mem_union_right _ hy
  refine ⟨⟨?_,fun _ hi _ hj ↦ h.inj (hx _ hi) (hx _ hj)⟩,
    ⟨?_,fun _ hi _ hj ↦ h.inj (hy _ hi) (hy _ hj)⟩,?_⟩
  · intro x hi
    have he := Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hd hi)
    simpa only [add_apply,he,add_zero] using h.one x (hx x hi)
  · intro x hi
    have he := Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hd.symm hi)
    simpa only [add_apply,he,zero_add] using h.one x (hy x hi)
  · intro x hi y hj he
    obtain rfl := h.inj (hx x hi) (hy y hj) he
    exact Finset.disjoint_left.mp hd hi hj

theorem support_of_sum {ι : Type*} (S : Finset ι) (f : ι → MarkedCycle)
    (hx : x ∈ (∑ i ∈ S, f i).support) : ∃ i ∈ S, x ∈ (f i).support := by
  rw [Finsupp.mem_support_iff, sum_apply] at hx
  simpa only [Finsupp.mem_support_iff] using Finset.exists_ne_zero_of_sum_ne_zero hx

theorem MultiplicityFree.sum {ι : Type*} (S : Finset ι) (f : ι → MarkedCycle)
    (hm : ∀ i ∈ S, MultiplicityFree (f i))
    (ha : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Apart (f i) (f j)) :
    MultiplicityFree (∑ i ∈ S, f i) := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert a S h ih =>
    rw [Finset.sum_insert h]
    apply (hm a (Finset.mem_insert_self _ _)).add
    · exact ih (fun i hi ↦ hm i (Finset.mem_insert_of_mem hi))
        (fun i hi j hj ↦ ha i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
    · intro x hx y hy
      obtain ⟨i,hi,hy⟩ := support_of_sum S f hy
      have hn : a ≠ i := by rintro rfl; exact h hi
      exact ha a (Finset.mem_insert_self _ _) i (Finset.mem_insert_of_mem hi) hn x hx y hy

/-- A partial map on generators preserves multiplicity freeness if its
signed output recovers the signed input whenever both terms survive. -/
theorem MultiplicityFree.map (hv : MultiplicityFree v)
    (f : MarkedCycle →ₗ[ℤ] MarkedCycle)
    (hm : ∀ X, MultiplicityFree (f (MYD.generator X)))
    (ha : ∀ X Y : ILS, point X.unmark ≠ point Y.unmark →
      Apart (f (MYD.generator X)) (f (MYD.generator Y))) :
    MultiplicityFree (f v) := by
  have he : v = ∑ x ∈ v.support, Finsupp.single x 1 := by
    calc
      v = ∑ x ∈ v.support, v x • Finsupp.single x (1 : ℤ) := (expansion v).symm
      _ = _ := Finset.sum_congr rfl fun x hx ↦ by rw [hv.one x hx,one_smul]
  rw [he, map_sum]
  apply MultiplicityFree.sum
  · rintro ⟨_,X,rfl⟩ _
    exact hm X
  · rintro ⟨_,X,rfl⟩ hx ⟨_,Y,rfl⟩ hy hn
    apply ha X Y
    intro hu
    apply hn
    exact hv.inj hx hy ((forgetPoint_eq X).trans (hu.trans (forgetPoint_eq Y).symm))

open DualPart SignatureCounts in
/-- Proposition 11.7. The two branches stay disjoint even after forgetting
all the marks, including the terminal tie in type B. -/
theorem prop_11_7_signed {dp : DualPart} {b : Bool} {τ : PBP} {w : PPSet}
    (h : OrbitInput dp (bdLabel b)) (hn : b = true ∨ dp ≠ [])
    (t : BDParam dp b τ w) (he : row dp 2 = row dp 3) :
    let A := (τ.plusCycle (τ.twiceCycle w)).realize
    let B := (τ.minusCycle (τ.twiceCycle w)).realize
    MultiplicityFree A ∧ MultiplicityFree B ∧ Apart A B := by
  have hm := MultiplicityFree.realize (τ.cycle_multiplicity w)
  rw [lemma_11_5_b_integral h hn t he] at hm
  exact hm.parts (branch_disjoint τ w)

end BMSZ.Orbit.MYD
