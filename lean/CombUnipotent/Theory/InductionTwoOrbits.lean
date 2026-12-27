import CombUnipotent.Theory.ParabolicScoped
import CombUnipotent.Theory.InductionPureLabel

/-! # A rank-one obstruction to the single-orbit argument in Counting Proposition 9.3 -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Orbit.SYD

namespace Langlands.RankOne

theorem metaplectic :
    DualOrbit [1,1] (root .M) ∧ bad [1,1] .M = [1] ∧ nb [1,1] .M = 1 := by
  refine ⟨⟨by decide,by simp,by decide,?_⟩,by decide,by decide⟩
  intro k _
  by_cases h : (1 : ℕ) = k <;> simp [h]
  omega

theorem splits_M : choices .M 1 [] = {(1,0),(0,1)} := by
  ext ⟨a,b⟩
  simp [choices,rows,oddFree,mem_splits,quaternionic,eqPair,Prod.le_def]
  omega

theorem splits_Dstar : choices .Dstar 2 [] = {(2,0),(0,2)} := by
  ext ⟨a,b⟩
  simp [choices,rows,oddFree,mem_splits,quaternionic,eqPair,Prod.le_def,bothEven]
  omega

theorem two (s : Kind) (n : ℕ) {a b : Signs} (hab : a ≠ b)
    (hc : choices s n [] = {a,b}) (hm : multiplicity s n 0 = 1) :
    let m := inductionMap s n (basis [])
    let u := point (term s n [] a)
    let v := point (term s n [] b)
    u ≠ v ∧ m.support = {u,v} ∧ m u = 1 ∧ m v = 1 := by
  dsimp only
  rw [inductionMap_basis]
  refine ⟨fun h ↦ hab (term_point_injective s n [] h),?_,?_,?_⟩
  · ext x
    rw [SYD.mem_support,hc]
    simp [eq_comm]
  · rw [coefficient (by rw [hc]; simp),show rows [] = 0 from rfl,hm]
    norm_num
  · rw [coefficient (by rw [hc]; simp),show rows [] = 0 from rfl,hm]
    norm_num

theorem two_M : (inductionMap .M 1 (basis [])).support.card = 2 := by
  obtain ⟨h,e,_,_⟩ := two .M 1 (by decide) splits_M rfl
  rw [e]
  simp [h]

theorem two_Dstar : (inductionMap .Dstar 2 (basis [])).support.card = 2 := by
  obtain ⟨h,e,_,_⟩ := two .Dstar 2 (by decide) splits_Dstar rfl
  rw [e]
  simp [h]

theorem counterexample : ∀ z : Point, (inductionMap .M 1 (basis [])).support ≠ {z} := by
  intro z e
  have := two_M
  simp [e] at this

end Langlands.RankOne

end BMSZ.Theory
