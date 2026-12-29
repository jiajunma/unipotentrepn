import CombUnipotent.Orbit.Eigenflag.CentralLocusTangent

/-! # The scalar line for an empty added column -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool}

theorem ranks_one_zero (h : xs.SortedGE) (hz : second xs ≤ 0) : ranks xs 1 = 0 := by
  have ha (ys : DualPart) (hs : ys.SortedGE) (hy : first ys ≤ 0) : ys.sum = 0 := by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      obtain ⟨hh,ht⟩ := sorted_cons.mp hs
      rw [first_cons] at hy
      rw [List.sum_cons,ih ht (hh.trans hy),add_zero]
      exact Nat.eq_zero_of_le_zero hy
  rw [ranks,List.drop_one]
  exact ha _ h.pairwise.tail.sortedGE (by rwa [first_tail])

/-- At insertion size zero the second-column condition forces
the matrix and the isotropic plane to vanish at every scalar. -/
theorem empty_incidence {a : ℂ} (hp : Partition o xs) (h₂ : second xs ≤ 0)
    (h : incidence C xs 0 T a P) : P = ⊥ ∧ T = 0 := by
  obtain ⟨ht,_,hd,_,hr⟩ := h
  have he := Submodule.finrank_eq_zero.mp hd
  subst P
  have hx := lost_rank ht ⊥ 1
  have hb := hr 1
  rw [ranks_one_zero hp.sorted h₂] at hb
  rw [inf_bot_eq,inf_bot_eq,finrank_bot,add_zero,add_zero,powerRank,pow_one] at hx
  exact ⟨rfl,range_eq_bot.mp (Submodule.finrank_eq_zero.mp (hx.symm.trans
    (Nat.eq_zero_of_le_zero hb)))⟩

/-- The centred image is precisely the scalar line. -/
theorem empty_image (hp : Partition o xs) (h₂ : second xs ≤ 0) (ht : T ∈ C.g)
    (hc : HasColumns T (glInduce o xs [0])) :
    T = 0 ∧ (∀ a : ℂ, ∀ P, incidence C xs 0 T a P ↔ P = ⊥) ∧
      ∀ y, y ∈ incidence_image C T xs 0 ↔ y.1 = 0 := by
  obtain ⟨P,hP⟩ := (central_locus_origin hp ht hc).1
  have h : incidence C xs 0 T 0 P := by
    simpa only [Prod.fst_zero,Prod.snd_zero,Submodule.coe_zero,add_zero] using hP
  obtain ⟨rfl,hT⟩ := empty_incidence hp h₂ h
  have he (a : ℂ) (Q : Submodule ℂ V) : incidence C xs 0 T a Q ↔ Q = ⊥ := by
    refine ⟨fun hh ↦ (empty_incidence hp h₂ hh).1,?_⟩
    rintro rfl
    exact ⟨ht,h.2.1,h.2.2.1,by simp,h.2.2.2.2⟩
  refine ⟨hT,he,fun y ↦ ?_⟩
  constructor
  · rintro ⟨Q,hQ⟩
    have hz := (empty_incidence hp h₂ hQ).2
    rw [hT,zero_add] at hz
    exact Subtype.ext hz
  · intro hy
    refine ⟨⊥,?_⟩
    rw [hy,Submodule.coe_zero,add_zero]
    exact (he _ _).mpr rfl

end BMSZ.Orbit.Eigenflag
