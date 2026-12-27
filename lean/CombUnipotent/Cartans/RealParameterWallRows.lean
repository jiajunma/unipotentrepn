import CombUnipotent.Cartans.RealParameterDoubleOrder

/-! # Fixed rows from the two kinds of wall columns -/

noncomputable section

namespace BMSZ.Counting.Continuation.Wall
open BMSZ.Theory.Annihilator
open scoped Classical Pointwise

open Module

variable {R I K V W : Type} [Ring R] [Algebra ℂ R]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

namespace AtWall

variable {a : I → K} {b : Basis I ℂ V} {c : Basis K ℂ W}
  {u : V →ₗ[ℂ] V} {v : W →ₗ[ℂ] W} (D : AtWall R a b c u v)

theorem nat_entry {i : I} (hi : Nontrivial (D.X i).V) (k : I) :
    ∃ n : ℕ, b.repr (u (b i)) k = n :=
  ⟨_,(D.realFormula i hi).vogan.coefficient k⟩

theorem nat_path {i j : I} (hi : Nontrivial (D.X i).V) (hj : Nontrivial (D.X j).V) (k : I) :
    ∃ n : ℕ, b.repr (u (b i)) k * b.repr (u (b k)) j = n := by
  rcases subsingleton_or_nontrivial (D.X k).V with hs | hs
  · have h : k ≠ j := by
      rintro rfl
      exact not_nontrivial_iff_subsingleton.mpr hs hj
    exact ⟨0,by simp [D.neg k hs,h]⟩
  · obtain ⟨m,hm⟩ := D.nat_entry hi k
    obtain ⟨n,hn⟩ := D.nat_entry hs j
    exact ⟨m*n,by rw [hm,hn,Nat.cast_mul]⟩

variable [Finite I] (hu : ∀ x, u (u x) = x)
include hu

theorem off {j : I} (hj : Nontrivial (D.X j).V) {i : I} (hne : i ≠ j) :
    b.repr (u (b i)) j = 0 := by
  rcases subsingleton_or_nontrivial (D.X i).V with hi | hi
  · simp [D.neg i hi,hne]
  let _ := Fintype.ofFinite I
  choose n hn using D.nat_path hi hj
  have hsum : (∑ k, n k) = 0 := by
    apply Nat.cast_injective (R := ℂ)
    rw [Nat.cast_sum,Nat.cast_zero]
    simp_rw [← hn]
    have h := congrArg (b.coord j) (hu (b i))
    conv_rhs at h => rw [Basis.coord_apply,b.repr_self_apply]
    rw [← b.sum_repr (u (b i))] at h
    simp only [map_sum,map_smul,Basis.coord_apply,smul_eq_mul] at h
    simpa [hne] using h
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ Nat.zero_le (n k))).mp hsum
  have he := hn j
  rw [(D.realFormula j hj).vogan.own,mul_one,hz j (Finset.mem_univ _),Nat.cast_zero] at he
  exact he

theorem coord {j : I} (hj : Nontrivial (D.X j).V) (x : V) :
    b.repr (u x) j = b.repr x j := by
  have h : b.coord j ∘ₗ u = b.coord j := by
    apply b.ext
    intro i
    rw [LinearMap.comp_apply,Basis.coord_apply,Basis.coord_apply,b.repr_self_apply]
    by_cases he : i = j
    · subst i
      simpa using (D.realFormula j hj).vogan.own
    · simpa [he] using D.off hu hj he
  exact LinearMap.congr_fun h x

end AtWall

end BMSZ.Counting.Continuation.Wall
