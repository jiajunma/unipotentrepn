import CombUnipotent.AC.SkewGenerators

/-! # Skew tensors which are nilpotent in the defining representation -/

noncomputable section
namespace BMSZ.AC.Growth
open Module Analysis.SectionTen.Moment Orbit Orbit.Levi BMSZ.Theory.Annihilator
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Counting.Continuation
open scoped Classical
open BMSZ.Theory.MixedBound Symbols Fock

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {Q : ClassicalSpace V}

def short (Q : ClassicalSpace V) : Set (matrixLie Q) :=
  {x | x.val ^ 3 = 0 ∨ ∀ y : matrixLie Q, ⁅x,y⁆ = 0}

/-- The third power vanishes even when the other vector is anisotropic. -/
theorem cube {v w : V} (hv : Q.B v v = 0) (hw : Q.B v w = 0) :
    elementary Q v w ∈ short Q := by
  left
  let a := (elementary Q v w).val
  have ha : a v = 0 := by
    rw [show a v = _ from elementary_apply (Q := Q) v w v,Q.B_swap v w,hv,hw]
    simp
  have hb : a w = Q.B w w • v := by
    rw [show a w = _ from elementary_apply (Q := Q) v w w,hw]
    simp
  apply LinearMap.ext
  intro z
  change a (a (a z)) = 0
  rw [show a z = _ from elementary_apply (Q := Q) v w z,map_sub,map_smul,map_smul,
    map_smul,ha,hb]
  simp [ha]

theorem alternating [FiniteDimensional ℂ V] (h : Q.ε = -1) :
    Submodule.span ℂ (short Q) = ⊤ := by
  let U := Submodule.span ℂ (short Q)
  have self (v : V) : elementary Q v v ∈ U := by
    have he := Q.B_swap v v
    rw [h] at he
    have hv : Q.B v v = 0 := by linear_combination he / 2
    exact Submodule.subset_span (cube hv hv)
  apply spans
  intro v w
  apply (U.smul_mem_iff (by norm_num : (2:ℂ) ≠ 0)).mp
  have he : (2:ℂ) • elementary Q v w =
      elementary Q (v+w) (v+w) - elementary Q v v - elementary Q w w := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change (2:ℂ) • (elementary Q v w).val x =
      (elementary Q (v+w) (v+w)).val x - (elementary Q v v).val x -
        (elementary Q w w).val x
    simp only [elementary_apply,h,map_add,LinearMap.add_apply]
    module
  rw [he]
  exact U.sub_mem (U.sub_mem (self _) (self _)) (self _)

variable {n : ℕ} (b : Basis (Fin n) ℂ V)

theorem self_zero (h : Q.ε = 1) (v : V) : elementary Q v v = 0 := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  change (elementary Q v v).val x = 0
  rw [elementary_apply,h,one_smul,sub_self]

theorem opposite (h : Q.ε = 1) (v w : V) :
    elementary Q w v = -elementary Q v w := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  change (elementary Q w v).val x = -(elementary Q v w).val x
  rw [elementary_apply,elementary_apply,h,one_smul,one_smul,neg_sub]

theorem central [FiniteDimensional ℂ V] (h : Q.ε = 1) {i j : Fin n}
    (hp : ∀ k, k = i ∨ k = j) :
    ∀ y : matrixLie Q, ⁅elementary Q (b i) (b j),y⁆ = 0 := by
  let x := elementary Q (b i) (b j)
  let a := LieAlgebra.ad ℂ (matrixLie Q) x
  have hx : a x = 0 := lie_self x
  have hg : a (elementary Q (b j) (b i)) = 0 := by
    rw [opposite h,map_neg,hx,neg_zero]
  have hk : a.ker = ⊤ := by
    apply basis_test b
    intro p q
    rw [LinearMap.mem_ker]
    rcases hp p with rfl|rfl <;> rcases hp q with rfl|rfl
    · rw [self_zero h,map_zero]
    · exact hx
    · exact hg
    · rw [self_zero h,map_zero]
  intro y
  exact LinearMap.mem_ker.mp (show y ∈ a.ker from hk.symm ▸ Submodule.mem_top)

end BMSZ.AC.Growth
