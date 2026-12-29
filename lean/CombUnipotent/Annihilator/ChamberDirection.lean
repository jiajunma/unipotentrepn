import CombUnipotent.Annihilator.HighestPositive

/-!
# Construct a positive Cartan direction without the Weyl group

Enlarge the subset of roots strictly positive on the current element.
Only the complementary subsystem enters the next choice of coroot.
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D}


namespace Flag.Roots
variable (R : B.Roots)


/-- Perturb a multiple of H without losing any strict inequalities. -/
theorem dilate (H X : B.h) :
    ∃ t : ℂ, ∀ a : R.positive, 0 < (a.val H).re → 0 < (a.val (t • H + X)).re := by
  let f (a : R.positive) := (1 - (a.val X).re) / (a.val H).re
  obtain ⟨t,ht⟩ := (Set.finite_range f).bddAbove
  refine ⟨(t : ℂ),fun a ha ↦ ?_⟩
  have le : f a ≤ t := ht (Set.mem_range_self a)
  have he := (div_le_iff₀ ha).mp le
  rw [map_add,map_smul,smul_eq_mul,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]
  exact zero_lt_one.trans_le (sub_le_iff_le_add.mp he)

def wallsAt (H : B.h) : Finset R.positive := Finset.univ.filter fun a ↦ a.val H = 0

theorem fewer_walls (H : B.h) (h : ∀ a : R.positive, a.val H = 0 ∨ 0 < (a.val H).re)
    (a : R.positive) (ha : a.val H = 0) :
    ∃ X : B.h, (∀ c : R.positive, c.val X = 0 ∨ 0 < (c.val X).re) ∧
      (R.wallsAt X).card < (R.wallsAt H).card := by
  obtain ⟨b,hb,hn⟩ := R.chamber_step H a ha
  obtain ⟨t,ht⟩ := R.dilate H (R.coroot b.val)
  let X := t • H + R.coroot b.val
  have eq (c : R.positive) (hc : c.val H = 0) : c.val X = c.val (R.coroot b.val) := by
    unfold X
    rw [map_add,map_smul,hc,smul_zero,zero_add]
  refine ⟨X,fun c ↦ ?_,Finset.card_lt_card ⟨?_,?_⟩⟩
  · rcases h c with hc|hc
    · rw [eq c hc]
      obtain ⟨n,he⟩ := R.root_integer c b
      have he' := hn c hc
      rw [he,Complex.intCast_re] at he'
      rw [he,Complex.intCast_re]
      rcases he'.eq_or_lt with he''|he''
      · have h0 : n = 0 := by exact_mod_cast he''.symm
        left
        rw [h0,Int.cast_zero]
      exact Or.inr he''
    exact Or.inr (ht c hc)
  · intro c hc
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,(h c).resolve_right ?_⟩
    intro hh
    have hpos : 0 < (c.val X).re := ht c hh
    rw [(Finset.mem_filter.mp hc).2,Complex.zero_re] at hpos
    exact lt_irrefl _ hpos
  intro hall
  have he : b.val X = 0 := (Finset.mem_filter.mp
    (hall (Finset.mem_filter.mpr ⟨Finset.mem_univ b,hb⟩))).2
  rw [eq b hb,R.pair _ b.prop] at he
  exact two_ne_zero he

theorem positive_cartan : R.PositiveDirection := by
  suffices ∀ n : ℕ, ∀ H : B.h, (R.wallsAt H).card = n →
      (∀ c : R.positive, c.val H = 0 ∨ 0 < (c.val H).re) → R.PositiveDirection by
    exact this _ 0 rfl (fun c ↦ Or.inl (map_zero _))
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro H he h
    by_cases hz : ∃ a : R.positive, a.val H = 0
    · obtain ⟨a,ha⟩ := hz
      obtain ⟨X,hx,lt⟩ := R.fewer_walls H h a ha
      exact ih _ (lt.trans_eq he) X rfl hx
    exact R.normalized (H := H) (fun a ↦ (h a).resolve_left (fun e ↦ hz ⟨a,e⟩))

end Flag.Roots
end BMSZ.Counting.Continuation.AV
