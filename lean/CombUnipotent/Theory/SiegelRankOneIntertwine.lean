import CombUnipotent.Theory.SiegelRankOneBasis

/-! # The joint map of the two extremal strings is a Harish-Chandra morphism -/

noncomputable section

namespace BMSZ.Theory.SiegelRankOne
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module

namespace Algebra
section Single
variable {K V W : Type} {χ : K → ℂ} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

variable {A : Algebra χ V} {B : Algebra χ W} {b : Bool} {v : V} {w : W}
  (e : A.Extremal b v) (s : A.Simple) (u : B.Extremal b w)

theorem compact (k : K) (x : V) : compare e s u (A.act k x) = B.act k (compare e s u x) := by
  suffices (compare e s u).comp (A.act k) = (B.act k).comp (compare e s u) from
    LinearMap.congr_fun this x
  apply (basis e s).ext
  intro n
  rw [LinearMap.comp_apply,LinearMap.comp_apply,basis_apply,grade e n k,map_smul,
    compare_apply,grade u n k]

theorem infinitesimal (c : Bool) (x : V) :
    compare e s u (A.step c x) = B.step c (compare e s u x) := by
  suffices (compare e s u).comp (A.step c) = (B.step c).comp (compare e s u) from
    LinearMap.congr_fun this x
  apply (basis e s).ext
  intro n
  rw [LinearMap.comp_apply,LinearMap.comp_apply,basis_apply,compare_apply]
  by_cases h : c = b
  · rw [h,← next,← next,compare_apply]
  rw [show c = !b by cases c <;> cases b <;> simp_all]
  cases n with
  | zero => rw [initial,initial,u.killed,e.killed,map_zero]
  | succ n => rw [opposite e n,opposite u n,map_smul,compare_apply]

end Single

variable {K I : Type} {χ : K → ℂ} [Fintype I] {V : I → Type}
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] {W : Type}
  [AddCommGroup W] [Module ℂ W]

structure Intertwines (A : ∀ i, Algebra χ (V i)) (B : Algebra χ W)
    (f : (∀ i, V i) →ₗ[ℂ] W) : Prop where
  compact : ∀ k x, f (fun i ↦ (A i).act k (x i)) = B.act k (f x)
  roots : ∀ b x, f (fun i ↦ (A i).step b (x i)) = B.step b (f x)

variable {A : ∀ i, Algebra χ (V i)} {B : Algebra χ W}
  {d : I → Bool} {v : ∀ i, V i} {w : I → W}
  (e : ∀ i, (A i).Extremal (d i) (v i)) (s : ∀ i, (A i).Simple)
  (u : ∀ i, B.Extremal (d i) (w i))

def joined : (∀ i, V i) →ₗ[ℂ] W :=
  ∑ i, (compare (e i) (s i) (u i)).comp (LinearMap.proj i)

theorem joined_apply (x : ∀ i, V i) :
    joined e s u x = ∑ i, compare (e i) (s i) (u i) (x i) := by
  simp [joined,LinearMap.sum_apply]

theorem compatible : Intertwines A B (joined e s u) := by
  constructor
  · intro k x
    rw [joined_apply,joined_apply,map_sum]
    exact Finset.sum_congr rfl (fun i _ ↦ compact _ _ _ _ _)
  · intro b x
    rw [joined_apply,joined_apply,map_sum]
    exact Finset.sum_congr rfl (fun i _ ↦ infinitesimal _ _ _ _ _)

theorem joined_basis (i : I) (n : ℕ) :
    joined e s u (Pi.basis (fun i ↦ basis (e i) (s i)) ⟨i,n⟩) =
      B.string (d i) (w i) n := by
  rw [Pi.basis_apply,joined_apply,Finset.sum_eq_single i]
  · simpa using compare_basis (e i) (s i) (u i) n
  · intro j _ h
    simp [Pi.single_eq_of_ne h]
  · simp

end Algebra

end BMSZ.Theory.SiegelRankOne
