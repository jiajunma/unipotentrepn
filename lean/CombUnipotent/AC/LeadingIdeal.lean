import CombUnipotent.AC.PositiveGrading

/-! # Leading ideals of arbitrary left ideals in a graded ring -/

noncomputable section
namespace BMSZ.AC.Saturation
open Module

variable {B : Type} [Ring B] {z : Parameter B}

namespace Pieces
variable (D : Pieces z)

/-- Terms in degree d of elements of the ideal of degree at most d. -/
def possible (L : Ideal B) (d : ℕ) : AddSubgroup B where
  carrier := {x | ∃ y ∈ L, D.part d y = x ∧ ∀ j, d < j → D.part j y = 0}
  zero_mem' := ⟨0,L.zero_mem,map_zero _,fun _ _ ↦ map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨a,ha,rfl,ea⟩ ⟨b,hb,rfl,eb⟩
    exact ⟨a+b,L.add_mem ha hb,map_add _ _ _,fun j h ↦ by rw [map_add,ea j h,eb j h,add_zero]⟩
  neg_mem' := by
    rintro _ ⟨a,ha,rfl,ea⟩
    exact ⟨-a,L.neg_mem ha,map_neg _ _,fun j h ↦ by rw [map_neg,ea j h,neg_zero]⟩

def leading (L : Ideal B) : AddSubgroup B where
  carrier := {x | ∀ d, D.part d x ∈ D.possible L d}
  zero_mem' d := by rw [map_zero]; exact (D.possible L d).zero_mem
  add_mem' hx hy d := by rw [map_add]; exact (D.possible L d).add_mem (hx d) (hy d)
  neg_mem' hx d := by rw [map_neg]; exact (D.possible L d).neg_mem (hx d)

theorem homogeneous_mul (L : Ideal B) {x : B} (hx : x ∈ D.leading L) (a : B) (i : ℕ) :
    D.part i a * x ∈ D.leading L := by
  intro d
  by_cases h : i ≤ d
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    obtain ⟨y,hy,e,hb⟩ := hx k
    refine ⟨D.part i a * y,L.mul_mem_left _ hy,?_,?_⟩
    · rw [D.mul_piece,D.mul_piece,e]
    intro j hj
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show i ≤ j by omega)
    rw [D.mul_piece,hb m (by omega),mul_zero]
  rw [D.mul_small (lt_of_not_ge h)]
  exact (D.possible L d).zero_mem

def initial (L : Ideal B) : Ideal B where
  carrier := D.leading L
  zero_mem' := (D.leading L).zero_mem
  add_mem' := (D.leading L).add_mem
  smul_mem' a x hx := by
    change a*x ∈ D.leading L
    obtain ⟨n,e⟩ := D.split a
    rw [← e,Finset.sum_mul]
    exact (D.leading L).sum_mem (fun i _ ↦ D.homogeneous_mul L hx a i)

theorem initial_mono : Monotone D.initial := by
  intro L M h x hx d
  obtain ⟨y,hy,e,hb⟩ := hx d
  exact ⟨y,h hy,e,hb⟩

theorem initial_homogeneous (L : Ideal B) : D.Homogeneous (D.initial L) := by
  intro i x hx j
  by_cases h : j = i
  · subst j
    rw [D.same]
    exact hx i
  rw [D.other h]
  exact (D.possible L j).zero_mem

/-- Equality of leading ideals detects equality under inclusion. -/
theorem of_initial {L M : Ideal B} (h : L ≤ M) (he : D.initial L = D.initial M) :
    L = M := by
  refine le_antisymm h fun x hx ↦ ?_
  obtain ⟨n,hn⟩ := D.bounded x
  induction n generalizing x with
  | zero =>
    obtain ⟨m,e⟩ := D.split x
    rw [← e,Finset.sum_eq_zero (fun i _ ↦ hn i (Nat.zero_le _))]
    exact L.zero_mem
  | succ n ih =>
    have ht : D.part n x ∈ D.initial M := by
      intro j
      by_cases hj : j = n
      · subst j
        exact ⟨x,hx,(D.same n x).symm,fun k hk ↦ hn k hk⟩
      rw [D.other hj]
      exact (D.possible M j).zero_mem
    rw [← he] at ht
    obtain ⟨y,hy,e,hb⟩ := ht n
    rw [D.same] at e
    have hxy := ih (x-y) (M.sub_mem hx (h hy)) (fun j hj ↦ by
      rw [map_sub]
      rcases hj.eq_or_lt with rfl|hj
      · exact sub_eq_zero.mpr e.symm
      rw [hn j hj,hb j hj,sub_self])
    exact (sub_add_cancel x y) ▸ L.add_mem hxy hy

end Pieces

end BMSZ.AC.Saturation
