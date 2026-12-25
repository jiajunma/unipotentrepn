import CombUnipotent.Orbit.PrescribedKernel

/-!
# Stable subspaces in the case where J interchanges signs

Choose a positive space P of half the desired dimension, rounded down.
Its sum with JP is stable. In the odd case add a stable line in a
complement. Equality of the two indices determines the radical.
-/

noncomputable section

namespace BMSZ.Orbit
open Module LinearMap Hermitian

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {S R : Submodule ℂ V} {q : Bool} {J : V →ₗ⋆[ℂ] V} {Q : Hermitian V} {m : ℕ}

theorem JSquare.relative_complement (hj : JSquare q J) (hs : Stable J S) (hr : Stable J R)
    (hl : R ≤ S) :
    ∃ T : Submodule ℂ V, T ≤ S ∧ Stable J T ∧ Disjoint R T ∧ R ⊔ T = S := by
  obtain ⟨T,ht,hc⟩ := hj.complement hr
  refine ⟨T ⊓ S,inf_le_right,Stable.inter ht hs,hc.disjoint.mono_right inf_le_left,?_⟩
  rw [← sup_inf_assoc_of_le _ hl,hc.sup_eq_top,top_inf_eq]

namespace Hermitian

theorem reduce_rad (hj : JSquare q J) (hs : Stable J S) (hr : Stable J (Q.rad S)) :
    ∃ T : Submodule ℂ V, T ≤ S ∧ Stable J T ∧ Disjoint (Q.rad S) T ∧
      Q.rad S ⊔ T = S ∧ Q.rad T = ⊥ := by
  obtain ⟨T,ht,hT,hd,he⟩ := hj.relative_complement hs hr inf_le_left
  refine ⟨T,ht,hT,hd,he,eq_bot_iff.mpr ?_⟩
  intro x hx
  have h : x ∈ Q.rad S := by
    refine ⟨ht hx.1,?_⟩
    rw [← he,Q.perp_sup]
    exact ⟨perp_comm.mp (show Q.rad S ≤ Q.perp S from inf_le_right) (ht hx.1),hx.2⟩
  exact Submodule.disjoint_def.mp hd _ h hx.1

variable [FiniteDimensional ℂ V]

/-- A half-dimensional positive subspace determines a stable
nondegenerate subspace of twice its dimension. -/
theorem paired_subspace (hj : JSquare q J) (hs : Stable J S)
    (he : ∀ x, Q.val (J x) = -Q.val x) (hm : m ≤ Q.index 1 S) :
    ∃ P : Submodule ℂ V, P ≤ S ∧ Stable J P ∧ finrank ℂ P = 2*m ∧
      ∀ T : Submodule ℂ V, P ≤ T → m ≤ Q.index 1 T := by
  obtain ⟨L,hl,hdef,hlr⟩ := Q.index_witness 1 S
  have hr : finrank ℂ (Fin m → ℂ) ≤ finrank ℂ L := by simp [hlr,hm]
  obtain ⟨a,ha⟩ := finrank_le_iff_exists_linearMap.mp hr
  let f := L.subtype.comp a
  let K : (Fin m → ℂ) ≃ₗ⋆[ℂ] (Fin m → ℂ) := starLinearEquiv ℂ
  let g : (Fin m → ℂ) →ₗ[ℂ] V := J.comp (f.comp K.toLinearMap)
  let P := range f ⊔ range g
  have hf (z) : f z ∈ S := hl (a z).property
  have hp : P ≤ S := sup_le (by rintro _ ⟨z,rfl⟩; exact hf z)
    (by rintro _ ⟨z,rfl⟩; exact hs _ (hf _))
  have hjp : Stable J P := by
    intro x hx
    obtain ⟨_,⟨v,rfl⟩,_,⟨w,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add,add_comm]
    refine Submodule.add_mem_sup ?_ ⟨K.symm v,show J (f (K (K.symm v))) = _ by rw [K.apply_symm_apply]⟩
    change J (J (f (K w))) ∈ range f
    rw [hj]
    exact Submodule.smul_mem _ _ ⟨_,rfl⟩
  have hi : Function.Injective f := L.subtype_injective.comp ha
  have hr' : finrank ℂ (range f) = m := by simp [finrank_range_of_inj hi]
  have hh (T : Submodule ℂ V) (ht : P ≤ T) : m ≤ Q.index 1 T := by
    have hd : Q.Definite 1 (range f) := by
      rintro _ ⟨x,rfl⟩
      exact hdef _ (a x).property
    exact hr' ▸ hd.bound (le_sup_left.trans ht)
  refine ⟨P,hp,hjp,?_,hh⟩
  have heq := exchange hjp he
  have h₁ := hh P le_rfl
  have h₂ := Q.index_rank P
  have h₃ : finrank ℂ (range g) ≤ m := by simpa using finrank_range_le g
  have h₄ := Submodule.finrank_sup_add_finrank_inf_eq (range f) (range g)
  change finrank ℂ P + _ = _ at h₄
  omega

theorem choose_balanced (hj : JSquare q J) (hs : Stable J S)
    (he : ∀ x, Q.val (J x) = -Q.val x) (hr : Stable J (Q.rad S))
    (hm : m + finrank ℂ (Q.rad S) ≤ finrank ℂ S) (hq : q → m % 2 = 0) :
    ∃ F : Submodule ℂ V, F ≤ S ∧ Stable J F ∧ Disjoint (Q.rad S) F ∧
      finrank ℂ F = m ∧ finrank ℂ (Q.rad F) = m % 2 := by
  obtain ⟨T,ht,hjt,hd,heq,ht0⟩ := reduce_rad hj hs hr
  have hdim := dim_sup hd
  rw [heq] at hdim
  have ht' := Q.index_rank T
  rw [ht0,finrank_bot,← exchange hjt he] at ht'
  obtain ⟨P,hp,hjp,hP,hb⟩ := paired_subspace hj hjt he (m := m/2) (by omega)
  obtain ⟨L,hl,hjl,hdis,he'⟩ := hj.relative_complement hjt hjp hp
  have hl' := dim_sup hdis
  rw [he'] at hl'
  obtain ⟨R,hr',hjr,hR⟩ := hj.select hjl (m := m%2) (by omega) (by intro h; rw [hq h])
  have hf := sup_le hp (hr'.trans hl)
  have hJF := hjp.sup hjr
  have hdim' : finrank ℂ (P ⊔ R : Submodule ℂ V) = m := by
    rw [dim_sup (hdis.mono_right hr')]; omega
  refine ⟨_,hf.trans ht,hJF,hd.mono_right hf,hdim',?_⟩
  have h₁ := hb _ (le_sup_left : P ≤ P ⊔ R)
  have h₂ := Q.index_rank (P ⊔ R)
  rw [← exchange hJF he] at h₂
  omega

end Hermitian
end BMSZ.Orbit
