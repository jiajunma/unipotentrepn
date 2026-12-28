import CombUnipotent.Theory.SiegelFrobeniusTests

/-! # The actual simultaneous map and its injectivity -/

noncomputable section

namespace BMSZ.Theory.SiegelFrobenius
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact

attribute [local instance] model_poly polynormable_quotient first_quotient full_smul full_t2
  dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large
variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} (P : F.SiegelFactors) (i : Cases s xs)
open StarExact.IntegralTests
variable (e : ∀ j, Copy P j)

def joint : (∀ j, F.space j) →L[ℂ] Space P where
  toFun x := ∑ j, (e j).map (x j)
  map_add' x y := by simp only [Pi.add_apply,map_add,Finset.sum_add_distrib]
  map_smul' c x := by simp only [Pi.smul_apply,map_smul,Finset.smul_sum,RingHom.id_apply]
  cont := continuous_finsetSum _ fun j _ ↦ (e j).map.continuous.comp (continuous_apply j)

theorem joint_apply (x : ∀ j, F.space j) : joint P e x = ∑ j, (e j).map (x j) := rfl

theorem compatible (g : R.G) (x) : joint P e (piAct F.action g x) = act P g (joint P e x) := by
  rw [joint_apply,joint_apply,map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ (e j).equivariant g (x j)

theorem contains : (e i).map.range ≤ (joint P e).range := by
  rintro _ ⟨x,rfl⟩
  refine ⟨Pi.single i x,?_⟩
  change joint P e (Pi.single i x) = (e i).map x
  rw [joint_apply,Finset.sum_eq_single i,Pi.single_eq_same]
  · intro j _ h
    rw [Pi.single_eq_of_ne h,map_zero]
  · exact fun hi ↦ (hi (Finset.mem_univ i)).elim

theorem detected (x : F.space i)
    (hx : ∀ g, test P i (e i).j (act P g ((e i).map x)) = 0) : x = 0 := by
  let T (g) := ((test P i (e i).j).comp (act P g)).comp (e i).map
  let S : Submodule ℂ (F.space i) := ⨅ g, (T g).ker
  have hs (v : F.space i) : v ∈ S ↔ ∀ g, test P i (e i).j (act P g ((e i).map v)) = 0 := by
    dsimp only [S]
    rw [Submodule.mem_iInf]
    rfl
  have hc : IsClosed (S : Set (F.space i)) := by
    dsimp only [S]
    rw [Submodule.coe_iInf]
    exact isClosed_iInter fun g ↦ (T g).isClosed_ker
  have hi (g v) (hv : v ∈ S) : F.action i g v ∈ S := by
    rw [hs]
    intro a
    rw [(e i).equivariant,mul]
    exact (hs v).mp hv _
  rcases simple F i S hc hi with h|h
  · have h' := (hs _).mpr hx
    rw [h] at h'
    exact h'
  have hz := (hs (SiegelRankOne.vector F i)).mp (by rw [h]; trivial) 1
  rw [unit] at hz
  exact (detects P i (e i) hz).elim

theorem injective (hc : Closed P) (hs : Separate P) :
    Function.Injective (joint P e) := by
  apply (LinearMap.ker_eq_bot (f := (joint P e).toLinearMap)).mp
  apply le_bot_iff.mp
  intro x hx
  change joint P e x = 0 at hx
  change x = 0
  funext i
  apply detected P i e (x i)
  intro g
  have ht := congrArg (fun y ↦ test P i (e i).j (act P g y)) hx
  simp only [joint_apply,map_sum,map_zero] at ht
  rw [Finset.sum_eq_single i] at ht
  · exact ht
  · intro j _ h
    rw [← (e j).equivariant]
    exact kills_other P i hc hs _ _ h.symm _
  · exact fun hi ↦ (hi (Finset.mem_univ i)).elim

end BMSZ.Theory.SiegelFrobenius
