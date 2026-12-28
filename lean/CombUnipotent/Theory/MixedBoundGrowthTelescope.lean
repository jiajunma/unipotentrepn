import CombUnipotent.Theory.MixedBoundGrowthRecursion

/-! # Summing the growth inequality over a dyadic interval -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open scoped Classical
open Module Submodule

variable {R : Type} [Ring R] [Algebra ℂ R] {I J : TwoSidedIdeal R}
  {V W : Submodule ℂ R} {n d : ℕ}


theorem interval (h : I ≤ J) {x : R} (hx : x ∈ J) (hr : ∀ r, r*x ∈ I → r ∈ I)
    (hv : V.FG) (h₁ : 1 ≤ V) (hxv : x ∈ V) (n m : ℕ) :
    m * size J V n ≤ size I V (n+m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul,← Nat.add_assoc]
    exact (Nat.add_le_add ih (increases J hv h₁ (by omega : n ≤ n+m+1))).trans
      (increment h hx hr hv hxv _)

theorem positive (h : I ≠ ⊤) (hv : V.FG) (h₁ : 1 ≤ V) (n : ℕ) : 0 < size I V n := by
  have := finite I hv n
  have hx : 1 ∈ V^n := Submodule.one_le.mp (one_le_pow₀ h₁)
  have he : (space I).mkQ 1 ≠ 0 := fun e ↦
    h (I.one_mem_iff.mp ((Submodule.Quotient.mk_eq_zero _).mp e))
  have : Nontrivial (image I V n) := ⟨⟨⟨_,Submodule.mem_map_of_mem hx⟩,0,
    fun e ↦ he (congrArg Subtype.val e)⟩⟩
  exact Module.finrank_pos

theorem majorant [IsNoetherianRing R] (hp : Prime I) (h : I < J)
    (hg : Growth I d) (hv : V.FG) (h₁ : 1 ≤ V) :
    ∃ C : ℕ, ∀ n, (n+1) * size J V n ≤ C * (n+1)^d := by
  obtain ⟨x,hx,hr⟩ := hp.regular h
  let W := V ⊔ ℂ ∙ x
  have hf : W.FG := hv.sup (Submodule.fg_span_singleton _)
  have ho : 1 ≤ W := h₁.trans le_sup_left
  obtain ⟨C,hC⟩ := hg W hf ho
  refine ⟨C * 2^d,fun n ↦ ?_⟩
  calc
    _ ≤ (n+1) * size J W n := Nat.mul_le_mul_left _ (enlarge J hf le_sup_left n)
    _ ≤ size I W (n+(n+1)) :=
      interval h.le hx hr hf ho (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)) n _
    _ ≤ C * (n+(n+1)+1)^d := hC _
    _ = _ := by rw [show n+(n+1)+1 = 2*(n+1) by omega,mul_pow,mul_assoc]

end BMSZ.Theory.MixedBound
