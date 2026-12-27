import CombUnipotent.Analysis.IntegralFockPull

/-! # A graded Hilbert argument for the null fibre of the target moment map -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock
open MvPolynomial
open scoped Classical

variable {ι : Type*}

structure Reynolds (ι : Type*) where
  avg : Module.End ℂ (Pol ι)
  fixed : ∀ p, avg (avg p) = avg p
  mul : ∀ p, avg p = p → ∀ q, avg (p*q) = p * avg q
  graded : Degree avg

namespace Reynolds
variable (R : Reynolds ι)

def positive : Set (Pol ι) :=
  {p | p ≠ 0 ∧ R.avg p = p ∧ ∃ d : ℕ, 0 < d ∧ p.IsHomogeneous d}

def hilbert : Ideal (Pol ι) := Ideal.span R.positive

theorem homogeneous {p : Pol ι} {d : ℕ} (hp : IsHomogeneous p d) :
    IsHomogeneous (R.avg p) d :=
  (mem_homogeneousSubmodule _ _).mp (R.graded d ⟨p,(mem_homogeneousSubmodule _ _).mpr hp⟩)

theorem component_fixed {p : Pol ι} (hf : R.avg p = p) (d : ℕ) :
    R.avg (homogeneousComponent d p) = homogeneousComponent d p := by
  have he (m : ℕ) (r : Slot ι m) :
      R.avg (homogeneousComponent d r.val) = homogeneousComponent d (R.avg r.val) := by
    rw [homogeneousComponent_of_mem r.property,homogeneousComponent_of_mem (R.graded m r)]
    split <;> simp
  have h : R.avg (homogeneousComponent d p) = homogeneousComponent d (R.avg p) := by
    rw [← decompose p,map_sum,map_sum,map_sum,map_sum]
    exact Finset.sum_congr rfl fun m _ ↦ he m _
  rwa [hf] at h

/-- To generate a fixed homogeneous element it suffices to multiply a
homogeneous invariant generator by a fixed coefficient of complementary degree. -/
theorem piece {d : ℕ} {p : Pol ι} (hp : p.IsHomogeneous d) (hf : R.avg p = p)
    {s : Set (Pol ι)} (hs : p ∈ Ideal.span s) (B : Submodule ℂ (Pol ι))
    (h : ∀ g ∈ s, ∃ e, g.IsHomogeneous e ∧ R.avg g = g ∧
      ∀ (m : ℕ) (x : Pol ι), m + e = d → x.IsHomogeneous m → R.avg x = x → g*x ∈ B) :
    p ∈ B := by
  have go (y : Pol ι) (hy : y ∈ Ideal.span s) (a : Pol ι) :
      R.avg (homogeneousComponent d (a*y)) ∈ B := by
    induction hy using Submodule.span_induction generalizing a with
    | mem g hg =>
      obtain ⟨e,he,hg,hh⟩ := h g hg
      rw [← decompose a,Finset.sum_mul,map_sum,map_sum]
      refine B.sum_mem fun m _ ↦ ?_
      have hm : IsHomogeneous (part m a).val m := homogeneousComponent_isHomogeneous m a
      rw [mul_comm,homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr (he.mul hm))]
      split
      · rw [R.mul _ hg]
        exact hh m _ (by omega) (R.homogeneous hm) (R.fixed _)
      rw [map_zero]
      exact B.zero_mem
    | zero => simp
    | add x y _ _ hx hy =>
      rw [mul_add,map_add,map_add]
      exact B.add_mem (hx a) (hy a)
    | smul b x _ hx =>
      rw [smul_eq_mul,← mul_assoc]
      exact hx (a*b)
  have ht := go p hs 1
  rwa [one_mul,homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr hp),
    ite_eq_left rfl,hf] at ht

theorem cutoff [Finite ι] :
    ∃ M : ℕ, ∀ n d : ℕ, n*M < d → ∀ p : Pol ι,
      p.IsHomogeneous d → R.avg p = p → p ∈ R.hilbert^n := by
  obtain ⟨s,hs,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset R.positive).mp
    (Ideal.fg_of_isNoetherianRing R.hilbert)
  let M := s.sup totalDegree
  refine ⟨M,?_⟩
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro d hd p hp hf
    by_cases hz : p = 0
    · simp [hz]
    have hi : p ∈ Submodule.span (Pol ι) (s : Set (Pol ι)) := by
      rw [← he]
      exact Submodule.subset_span (show p ∈ R.positive from ⟨hz,hf,d,by omega,hp⟩)
    apply R.piece hp hf (s := ↑s) hi ((R.hilbert^(n+1)).restrictScalars ℂ)
    intro g hg
    obtain ⟨hn,hr,e,he',hge⟩ := hs hg
    refine ⟨e,hge,hr,?_⟩
    intro m x heq hx hx'
    have hbound : e ≤ M := (hge.totalDegree hn).symm.le.trans (Finset.le_sup hg)
    rw [Nat.succ_mul] at hd
    change g*x ∈ R.hilbert^(n+1)
    rw [pow_succ']
    exact Ideal.mul_mem_mul (Ideal.subset_span (hs hg)) (ih m (by omega) x hx hx')

end Reynolds
end BMSZ.Analysis.SectionTen.Moment.Fock
