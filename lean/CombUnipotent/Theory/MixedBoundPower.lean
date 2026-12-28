import CombUnipotent.Theory.PrimitiveIntersection

/-! # Powers of a two-sided ideal and prime quotients -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open scoped Classical

variable {R : Type} [Ring R] {I J K : TwoSidedIdeal R}


/-- Two nonzero two-sided ideals of the quotient have nonzero product. -/
def Prime (I : TwoSidedIdeal R) : Prop :=
  I ≠ ⊤ ∧ ∀ A B : TwoSidedIdeal R, I < A → I < B → ∃ x ∈ A, ∃ y ∈ B, x*y ∉ I

/-- The inclusion of the indicated power of an ideal, using products of
generators. The zero-th power contains the empty product. -/
def Power (K : TwoSidedIdeal R) (n : ℕ) (I : TwoSidedIdeal R) : Prop :=
  ∀ xs : List R, xs.length = n → (∀ x ∈ xs, x ∈ K) → xs.prod ∈ I

theorem Power.one (h : K ≤ I) : Power K 1 I := by
  intro xs hx hs
  obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp hx
  simpa using h (hs x (by simp))

theorem Power.join {m n : ℕ} {A B : TwoSidedIdeal R} (ha : Power K m A) (hb : Power K n B)
    (h : ∀ x ∈ A, ∀ y ∈ B, x*y ∈ I) : Power K (m+n) I := by
  intro xs hx hs
  rw [← xs.prod_take_mul_prod_drop m]
  refine h _ (ha _ ?_ ?_) _ (hb _ ?_ ?_)
  · rw [List.length_take,hx,min_eq_left (by omega)]
  · exact fun x h ↦ hs x (List.mem_of_mem_take h)
  · rw [List.length_drop,hx]
    omega
  exact fun x h ↦ hs x (List.mem_of_mem_drop h)

theorem ascending [IsNoetherianRing R] :
    WellFounded (fun J I : TwoSidedIdeal R ↦ I < J) := by
  have hw : WellFounded (fun J I : Ideal R ↦ I < J) := wellFounded_gt
  refine (InvImage.wf TwoSidedIdeal.asIdeal hw).mono fun J I h ↦ ?_
  exact lt_of_le_of_ne (TwoSidedIdeal.asIdeal.monotone h.le)
    (fun e ↦ h.ne (TwoSidedIdeal.asIdeal_injective e))

theorem power_of_primes [IsNoetherianRing R]
    (h : ∀ J, I ≤ J → Prime J → K ≤ J) : ∃ n, Power K n I := by
  induction I using (ascending (R := R)).induction with
  | h I ih =>
    by_cases hi : I = ⊤
    · exact ⟨1,Power.one (hi ▸ le_top)⟩
    by_cases hp : Prime I
    · exact ⟨1,Power.one (h I le_rfl hp)⟩
    obtain ⟨A,B,ha,hb,hp⟩ : ∃ A B : TwoSidedIdeal R, I < A ∧ I < B ∧
        ∀ x ∈ A, ∀ y ∈ B, x*y ∈ I := by
      have hn : ¬∀ A B : TwoSidedIdeal R, I < A → I < B → ∃ x ∈ A, ∃ y ∈ B, x*y ∉ I :=
        fun e ↦ hp ⟨hi,e⟩
      push Not at hn
      exact hn
    obtain ⟨m,hm⟩ := ih A ha (fun J hj ↦ h J (ha.le.trans hj))
    obtain ⟨n,hn⟩ := ih B hb (fun J hj ↦ h J (hb.le.trans hj))
    exact ⟨m+n,hm.join hn hp⟩

end BMSZ.Theory.MixedBound
