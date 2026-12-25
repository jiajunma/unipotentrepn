import CombUnipotent.Orbit.QuaternionicFrame

/-! # Orientation compatibility of quaternionic flags, Counting Remark 6.2(c) -/

noncomputable section

namespace BMSZ.Orbit.Orientation
open Module ClassicalSpace

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {k m : ℕ} {x : Fin k → V}

theorem Frame.flag_pair (h : Frame C P x) (hp : Isotropic C P) (he : C.ε = 1)
    (hd : C.d = -1) (s t : Slot k) :
    C.B (flag C x s) (flag C x t) = if partner s = t then 1 else 0 := by
  rcases s with ⟨i|i,b⟩ <;> rcases t with ⟨j|j,c⟩
  · change C.B (left C x i b) (left C x j c) = _
    rw [hp.null _ (h.left_mem hp i b) _ (h.left_mem hp j c)]
    simp [partner]
  · change C.B (left C x i b) (flag C x (.inr j,c)) = _
    rw [h.pair he hd i j b c]
    cases b <;> cases c <;> simp [partner]
  · change C.B (flag C x (.inr i,b)) (left C x j c) = _
    rw [C.B_swap,he,one_mul,h.pair he hd j i c b]
    cases b <;> cases c <;> simp [partner,eq_comm]
  · rw [flag_right he hd,flag_right he hd,map_neg,map_neg,LinearMap.neg_apply,neg_neg,C.B_L,
      C.B_J,hp.null _ (h.left_mem hp i (!b)) _ (h.left_mem hp j (!c))]
    simp [partner]

theorem Frame.anti_gram (h : Frame C P x) (hp : Isotropic C P) (he : C.ε = 1)
    (hd : C.d = -1) : gram C (flag C x ∘ (order k).symm) = anti (2*(2*k)) := by
  ext i j
  obtain ⟨i,rfl⟩ := (order k).surjective i
  obtain ⟨j,rfl⟩ := (order k).surjective j
  simp [gram,anti,h.flag_pair hp he hd,← order_partner]

theorem Frame.first (h : Frame C P x) (hp : Isotropic C P)
    (i : Fin (2*(2*k))) (hi : i.val < 2*k) : (flag C x ∘ (order k).symm) i ∈ P := by
  obtain ⟨⟨j|j,b⟩,rfl⟩ := (order k).surjective i
  · rw [Function.comp_apply,Equiv.symm_apply_apply]; exact h.left_mem hp j b
  · change (position (Sum.inr j,b)).val < 2*k at hi
    simp only [position] at hi
    omega

theorem anti_independent {v : Fin m → V} (h : gram C v = anti m) :
    LinearIndependent ℂ v := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hx := congrArg (C.B (v i.rev)) hg
  have he (j : Fin m) : C.B (v i.rev) (v j) = if i = j then 1 else 0 := by
    change gram C v i.rev j = _
    rw [h]; simp [anti]
  simpa [map_sum,he] using hx

/-- The first half of a Witt basis lies in P. Its top wedge agrees
with a list of pairs i·u, Ju, with precisely the sign of (6.5). -/
theorem compatible [FiniteDimensional ℂ V] (hp : Isotropic C P)
    (he : C.ε = 1) (hd : C.d = -1) (hk : finrank ℂ P = 2*k)
    (hn : finrank ℂ V = 2*(2*k)) :
    ∃ (b : Basis (Fin (2*(2*k))) ℂ V) (u : Fin k ⊕ Fin k → V),
      gram C b = anti (2*(2*k)) ∧ (∀ i, i.val < 2*k → b i ∈ P) ∧
      ∀ F : V [⋀^Fin (2*(2*k))]→ₗ[ℂ] ℂ,
        F (quaternionicList C u ∘ (order k).symm) = F b := by
  obtain ⟨x,h⟩ := Frame.exists_of_dim hp he hd hk
  have ha := h.anti_gram hp he hd
  have hi := anti_independent ha
  have hs := hi.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin,hn])
  refine ⟨Basis.mk hi hs.ge,roots C x,?_⟩
  rw [Basis.coe_mk]
  exact ⟨ha,h.first hp,wedge_eq C x⟩

end BMSZ.Orbit.Orientation
