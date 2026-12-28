import CombUnipotent.Theory.SiegelMinorValues

/-! # Both compact tensor inclusions from the same box removal -/

noncomputable section

namespace BMSZ.Theory.SiegelMinor
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open SiegelSeed Diagonal.Forms SiegelSteps SiegelCasimir
attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {R : ClassicalGroup} {L : Sections R}
  {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {i : Cases s xs} {u : F.Coordinates i}
  {ψ : u.frame.native.large →* ℂ} (B : ScalarSection u ψ L)

variable {χ : R.native.K →* ℂ} {D : Components L χ} {b : Bool}
  {A₀ : Operators D b} {V W : Submodule ℂ L.X} {n N : ℕ} {x : Fin n → ℕ} {j : Fin n}

namespace Columns
variable {B} (G : Columns B A₀ n)

variable (hx : Antitone x) (hj : 0 < x j) (hy : Antitone (down x j))
  (hv : G.shape x V) (hw : G.shape (down x j) W) (hb : ∀ i, x i ≤ N)

theorem down_le (h : ∀ i, x i ≤ N) (j : Fin n) (i : Fin n) : down x j i ≤ N := by
  by_cases he : i = j
  · subst i
    rw [down,Function.update_self]
    have := h j
    omega
  rw [down,Function.update_of_ne he]
  exact h i

include hx hj hy hv hw

include hb in
theorem forward : V ≤ products A₀.ops W := by
  apply recover B
  rw [hv N hb]
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨t,r⟩,rfl⟩
  let K (a : Fin (j.val+1)) : R.native.K → ℂ := fun k ↦
    G.g (k*t.k) (r (x j-1) a.val) j.val *
      G.orbit (down x j) N (t,Function.update r (x j-1) (remove (r (x j-1)) a.val)) k
  have he : G.orbit x N (t,r) =
      ∑ a : Fin (j.val+1), (-1:ℂ)^(a.val+j.val) • K a := by
    funext k
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,K,orbit,basis]
    rw [grow _ _ hx hj hy hb,Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  rw [he]
  refine Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ ?_
  exact multiply B (t.direct _ _ j.isLt) (G.member hw (down_le hb j) t _)

include hb in
theorem reverse : W ≤ products A₀.ops V := by
  apply recover B
  rw [hw N (down_le hb j)]
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨t,r⟩,rfl⟩
  let K (v : Fin G.rows) : R.native.K → ℂ := fun k ↦ conj (G.g (k*t.k) v j.val) *
    G.orbit x N (t,Function.update r (x j-1) (append (r (x j-1)) j.val v)) k
  have he : G.orbit (down x j) N (t,r) = ∑ v : Fin G.rows, K v := by
    funext k
    simp only [Finset.sum_apply,K,orbit,basis]
    rw [shrink _ _ hx hj hy hb (G.orthogonal (k*t.k) _ j.isLt),Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    ring
  rw [he]
  refine Submodule.sum_mem _ fun v _ ↦ ?_
  exact multiply B (t.adjoint _ _ j.isLt) (G.member hv hb t _)

theorem both : W ≤ products A₀.ops V ∧ V ≤ products A₀.ops W := by
  have h (i) : x i ≤ ∑ r, x r :=
    Finset.single_le_sum (f := x) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  exact ⟨G.reverse hx hj hy hv hw h,G.forward hx hj hy hv hw h⟩

end Columns

end BMSZ.Theory.SiegelMinor
