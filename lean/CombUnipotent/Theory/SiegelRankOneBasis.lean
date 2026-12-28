import CombUnipotent.Theory.SiegelRankOneAlgebra

/-! # A basis and comparison for an irreducible extremal module -/

noncomputable section

namespace BMSZ.Theory.SiegelRankOne
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module

variable {K V W : Type} {χ : K → ℂ} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

theorem degree_injective (b : Bool) : Function.Injective (degree b) := by
  intro n m h
  cases b <;> simp [degree,sign] at h <;> omega

theorem degree_both {b b' : Bool} {n m : ℕ} (h : degree b n = degree b' m) :
    b = b' ∧ n = m := by
  cases b <;> cases b' <;> simp [degree,sign] at h ⊢ <;> omega

theorem degree_exhaust {d : ℤ} (hd : d ≠ 0) : ∃ b n, degree b n = d := by
  rcases lt_or_gt_of_ne hd with h | h
  · exact ⟨false,(-d-1).toNat,by simp [degree,sign]; omega⟩
  · exact ⟨true,(d-1).toNat,by simp [degree,sign]; omega⟩

namespace Algebra
variable {A : Algebra χ V} {B : Algebra χ W} {b : Bool} {v : V} {w : W}
  (e : A.Extremal b v) (s : A.Simple) (u : B.Extremal b w)

include e s in
theorem spans : Submodule.span ℂ (Set.range (A.string b v)) = ⊤ := by
  let S := Submodule.span ℂ (Set.range (A.string b v))
  have hs (n : ℕ) : A.string b v n ∈ S := Submodule.subset_span (Set.mem_range_self n)
  apply s
  · intro k
    suffices S ≤ S.comap (A.act k) from fun _ h ↦ this h
    apply Submodule.span_le.mpr
    rintro _ ⟨n,rfl⟩
    rw [SetLike.mem_coe,Submodule.mem_comap,grade e n k]
    exact S.smul_mem _ (hs n)
  · intro c
    suffices S ≤ S.comap (A.step c) from fun _ h ↦ this h
    apply Submodule.span_le.mpr
    rintro _ ⟨n,rfl⟩
    rw [SetLike.mem_coe,Submodule.mem_comap]
    by_cases h : c = b
    · rw [h,← next]
      exact hs _
    rw [show c = !b by cases c <;> cases b <;> simp_all]
    cases n with
    | zero => rw [initial,e.killed]; exact S.zero_mem
    | succ n => rw [opposite e n]; exact S.smul_mem _ (hs n)
  · intro h
    exact nonzero e 0 (Submodule.mem_bot ℂ |>.mp (h ▸ hs 0))

def basis (e : A.Extremal b v) (s : A.Simple) : Basis ℕ ℂ V :=
  Basis.mk (A.independent (degree b) (degree_injective b) (A.string b v)
    (grade e) (nonzero e)) (spans e s).ge

theorem basis_apply (n : ℕ) : basis e s n = A.string b v n := by
  exact Basis.mk_apply _ _ _

def compare (e : A.Extremal b v) (s : A.Simple) (_u : B.Extremal b w) : V →ₗ[ℂ] W :=
  (basis e s).constr ℂ (B.string b w)

theorem compare_basis (n : ℕ) : compare e s u (basis e s n) = B.string b w n :=
  (basis e s).constr_basis ℂ _ n

theorem compare_apply (n : ℕ) : compare e s u (A.string b v n) = B.string b w n := by
  rw [← basis_apply e s n,compare_basis]

end Algebra

end BMSZ.Theory.SiegelRankOne
