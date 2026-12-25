import CombUnipotent.Orbit.HalfRank

/-! # Choosing the heads of Jordan strings intrinsically -/

noncomputable section

namespace BMSZ.Orbit.Jordan
open Module LinearMap HalfFlag Hermitian

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {T : Module.End ℂ V}
  {P : Submodule ℂ V} {n m : ℕ}

/-- The vectors of height at most n+1 which belong to shorter
strings or are images of vectors in longer strings. -/
def lower (T : Module.End ℂ V) (n : ℕ) := (level T (n+1)).comap (T^n)

theorem lower_le (T : Module.End ℂ V) (n : ℕ) : lower T n ≤ ker (T^(n+1)) := by
  intro x hx
  rw [mem_ker,pow_succ',Module.End.mul_eq_comp,comp_apply]
  exact hx.1

theorem lower_small (T : Module.End ℂ V) (n : ℕ) : ker (T^n) ≤ lower T n := ker_le_comap _

theorem lower_map (T : Module.End ℂ V) (n : ℕ) :
    (lower T n).map (T^n) = level T (n+1) := by
  rw [lower,Submodule.map_comap_eq,level,inf_eq_right.mpr
    (inf_le_right.trans (image_pow_le T n.le_succ) : level T (n+1) ≤ _)]

theorem lower_eq (T : Module.End ℂ V) (n : ℕ) :
    lower T n = ker (T^(n+1)) ⊓ (ker (T^n) ⊔ range T) := by
  refine le_antisymm (le_inf (lower_le T n) ?_) ?_
  · intro x hx
    obtain ⟨y,hy⟩ := hx.2
    rw [pow_succ,Module.End.mul_eq_comp,comp_apply] at hy
    exact Submodule.mem_sup.mpr ⟨x-T y,mem_ker.mpr (by rw [map_sub,hy,sub_self]),_,
      ⟨y,rfl⟩,sub_add_cancel _ _⟩
  · rintro x ⟨hx,hx'⟩
    constructor
    · change T ((T^n) x) = 0
      rw [← mul_apply_eq_comp,← pow_succ']; exact hx
    · obtain ⟨z,hz,_,⟨y,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hx'
      exact ⟨y,by rw [map_add,mem_ker.mp hz,zero_add,pow_succ,Module.End.mul_eq_comp,comp_apply]⟩

/-- A complement for representatives of strings of length n+1. -/
structure Head (T : Module.End ℂ V) (n : ℕ) (P : Submodule ℂ V) : Prop where
  disjoint : Disjoint (lower T n) P
  cover : lower T n ⊔ P = ker (T^(n+1))

theorem Head.le (h : Head T n P) : P ≤ ker (T^(n+1)) := h.cover ▸ le_sup_right

theorem exists_head (T : Module.End ℂ V) (n : ℕ) : ∃ P, Head T n P := by
  obtain ⟨S,hs⟩ := (lower T n).exists_isCompl
  refine ⟨S ⊓ ker (T^(n+1)),hs.disjoint.mono_right inf_le_left,?_⟩
  rw [← sup_inf_assoc_of_le _ (lower_le T n),hs.sup_eq_top,top_inf_eq]

theorem ker_generated (h : Head T n P) {Q : Submodule ℂ V} (hp : P ≤ Q)
    (hk : ker (T^n) ≤ Q ⊔ range T) : ker (T^(n+1)) ≤ Q ⊔ range T := by
  rw [← h.cover,lower_eq]
  exact sup_le (inf_le_right.trans (sup_le hk le_sup_right)) (hp.trans le_sup_left)

theorem spans {H : ℕ → Submodule ℂ V} (hh : ∀ i, Head T i (H i)) (ht : T^m = 0)
    (hq : ∀ x ∈ P, T x ∈ P) (hi : ∀ i < m, H i ≤ P) : P = ⊤ := by
  have hk (n : ℕ) (hn : n ≤ m) : ker (T^n) ≤ P ⊔ range T := by
    induction n with
    | zero =>
      rw [pow_zero]; exact (le_of_eq (ker_id (R := ℂ) (M := V))).trans bot_le
    | succ n ih => exact ker_generated (hh n) (hi _ hn) (ih (by omega))
  have htop := hk m le_rfl
  rw [ht,ker_zero] at htop
  have hv (n : ℕ) {x : V} (hx : x ∈ P) : (T^n) x ∈ P := by
    induction n with
    | zero => exact hx
    | succ n ih => rw [pow_succ',Module.End.mul_eq_comp,comp_apply]; exact hq _ ih
  have hr (n : ℕ) (hn : n ≤ m) : range (T^n) ≤ P := by
    induction hn using Nat.decreasingInduction with
    | self => rw [ht,range_zero]; exact bot_le
    | of_succ n _ ih =>
      rintro _ ⟨x,rfl⟩
      obtain ⟨y,hy,_,⟨z,rfl⟩,rfl⟩ := Submodule.mem_sup.mp (htop (show x ∈ (⊤ : Submodule ℂ V) from trivial))
      rw [map_add]
      exact P.add_mem (hv n hy) (ih ⟨z,by rw [pow_succ,Module.End.mul_eq_comp,comp_apply]⟩)
  specialize hr 0 (Nat.zero_le _)
  rw [pow_zero] at hr
  exact top_unique ((ge_of_eq (range_id (R := ℂ) (M := V))).trans hr)

end BMSZ.Orbit.Jordan
