import CombUnipotent.Orbit.Intertwining

/-! # Existence of real and quaternionic subspaces of prescribed signature -/

noncomputable section

namespace BMSZ.Orbit

open Module LinearMap Hermitian ClassicalSpace
open scoped ComplexConjugate

variable {U V W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] {q : Bool} {J : V →ₗ⋆[ℂ] V} {K : W →ₗ⋆[ℂ] W}
  {S : Submodule ℂ V} {m : ℕ}

theorem JSquare.of_classical {C : ClassicalSpace V} (he : C.ε * C.d = jsign q) :
    JSquare q C.J := fun v ↦ by rw [C.J_sq,he]

theorem JSquare.mem_iff (hj : JSquare q J) (hs : Stable J S) (x : V) :
    J x ∈ S ↔ x ∈ S := by
  refine ⟨fun hx ↦ ?_,hs _⟩
  have he := hs _ hx
  rw [hj,S.smul_mem_iff (left_ne_zero_of_mul_eq_one (jsign_sq q))] at he
  exact he

theorem Intertwines.stable_comap {T : Submodule ℂ W} (ht : Stable K T)
    {f : V →ₗ[ℂ] W} (hf : Intertwines J K f) : Stable J (T.comap f) := by
  intro x hx
  rw [Submodule.mem_comap,← hf]
  exact ht _ hx

theorem Stable.inter {T : Submodule ℂ V} (hs : Stable J S) (ht : Stable J T) :
    Stable J (S ⊓ T) := fun x hx ↦ ⟨hs x hx.1,ht x hx.2⟩

variable [FiniteDimensional ℂ V]

theorem JSquare.copy [FiniteDimensional ℂ W] (hj : JSquare q J) (hs : Stable J S)
    (hk : JSquare q K) (hd : finrank ℂ W ≤ finrank ℂ S) :
    ∃ P : Submodule ℂ V, P ≤ S ∧ Stable J P ∧ finrank ℂ P = finrank ℂ W := by
  obtain ⟨f,hf,hi⟩ := hk.embedding (hj.restrict hs) hd
  let g := S.subtype.comp f
  have hg : Function.Injective g := S.subtype_injective.comp hi
  refine ⟨range g,?_,?_,finrank_range_of_inj hg⟩
  · rintro _ ⟨x,rfl⟩; exact (f x).property
  · rintro _ ⟨x,rfl⟩
    exact ⟨K x,congrArg Subtype.val (hf x).symm⟩

theorem JSquare.select (hj : JSquare q J) (hs : Stable J S)
    (hd : m ≤ finrank ℂ S) (hq : q → m % 2 = 0) :
    ∃ P : Submodule ℂ V, P ≤ S ∧ Stable J P ∧ finrank ℂ P = m := by
  cases q with
  | false =>
    have he : finrank ℂ (Coord m) = m := by simp [Coord]
    rw [← he] at hd ⊢
    exact hj.copy hs (of_classical (C := compactOrthogonal m) (mul_one _)) hd
  | true =>
    have he : finrank ℂ (Coord (m/2) × Coord (m/2)) = m := by
      have := hq rfl
      simp only [Coord,finrank_prod,finrank_pi,Fintype.card_fin]
      omega
    rw [← he] at hd ⊢
    exact hj.copy hs (of_classical (C := compactQuaternionic (m/2)) (mul_one _)) hd

namespace Hermitian

variable {Q : Hermitian V} {δ : ℝ}

omit [FiniteDimensional ℂ V] in
theorem fixed_positive (hs : Stable J S) (hj : JSquare false J)
    (he : ∀ x y, Q.B (J x) (J y) = conj (Q.B x y))
    {x : V} (hx : x ∈ S) (hp : 0 < δ * Q.val x) :
    ∃ y ∈ S, J y = y ∧ 0 < δ * Q.val y := by
  have hsq : J (J x) = x := by rw [hj]; simp [jsign]
  by_contra! hn
  have h₁ := hn _ (S.add_mem hx (hs _ hx)) (by rw [map_add,hsq,add_comm])
  have h₂ := hn _ (S.smul_mem Complex.I (S.sub_mem hx (hs _ hx))) (by
    rw [map_smulₛₗ,map_sub,hsq,Complex.conj_I,neg_smul,← smul_neg,neg_sub])
  rw [Q.val_smul,Complex.normSq_I,one_mul,sub_eq_add_neg,← neg_one_smul ℂ] at h₂
  simp only [val,Q.add,Q.add_right,he,Q.smul,Q.smul_right,map_neg,map_one,neg_one_mul,
    neg_neg,Complex.add_re,Complex.neg_re,Complex.conj_re] at h₁ h₂ hp
  linarith

theorem fixed_index (δ : ℝ) (hs : Stable J S) (hj : JSquare false J)
    (he : ∀ x y, Q.B (J x) (J y) = conj (Q.B x y)) :
    ∃ P : Submodule ℂ V, P ≤ S ∧ Q.Definite δ P ∧ Stable J P ∧ finrank ℂ P = Q.index δ S := by
  obtain ⟨P,hp,hd,hjP,hm⟩ := Q.stable_maximum J δ S
  refine ⟨P,hp,hd,hjP,hd.of_perp_nonpos hp ?_⟩
  intro x hx
  by_contra! hpos
  have hh : Stable J (Q.perp P) := by
    intro v hv w hw
    have hz := he v (J w)
    rw [hj,show jsign false = 1 from rfl,one_smul,hv _ (hjP _ hw),map_zero] at hz
    exact hz
  obtain ⟨y,hy,hyJ,hpy⟩ := fixed_positive (Stable.inter hs hh) hj he hx hpos
  have hl : ℂ ∙ y ≤ S ⊓ Q.perp P := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hy)
  have hs' : Stable J (ℂ ∙ y) := by
    intro v hv
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [map_smulₛₗ,hyJ]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have hsum := hd.sum (Definite.span hpy) (perp_comm.mpr (hl.trans inf_le_right))
  have hb := hm _ (sup_le hp (hl.trans inf_le_left)) hsum (hjP.sup hs')
  have hu := Submodule.eq_of_le_of_finrank_le le_sup_left hb
  have hyP : y ∈ P := by rw [hu]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self y)
  simp [val,hy.2 _ hyP] at hpy

theorem choose_definite (hj : JSquare q J) (hs : Stable J S)
    (he : ∀ x y, Q.B (J x) (J y) = conj (Q.B x y)) (δ : ℝ)
    (hm : m ≤ Q.index δ S) (hq : q → m % 2 = 0) :
    ∃ P : Submodule ℂ V, P ≤ S ∧ Stable J P ∧ Q.Definite δ P ∧ finrank ℂ P = m := by
  have hh : ∃ P : Submodule ℂ V, P ≤ S ∧ Q.Definite δ P ∧ Stable J P ∧ finrank ℂ P = Q.index δ S := by
    cases q with
    | false => exact fixed_index δ hs hj he
    | true =>
      have hsq (x : V) : J (J x) = -x := by rw [hj]; simp [jsign]
      apply stable_index δ hs hsq he
      intro x
      have hz := he x (J x)
      rw [hsq,← neg_one_smul ℂ,Q.smul_right,Q.herm] at hz
      have hn : Q.B (J x) x = 0 := neg_eq_self.mp (by simpa using hz)
      exact Q.swap_zero hn
  obtain ⟨P,hp,hd,hs',heq⟩ := hh
  rw [← heq] at hm
  obtain ⟨T,ht,hjT,hT⟩ := hj.select hs' hm hq
  exact ⟨T,ht.trans hp,hjT,fun x hx ↦ hd x (ht hx),hT⟩


/-- Each bounded pair of indices with the quaternionic divisibility
condition occurs on a stable nondegenerate subspace. -/
theorem choose_signature (hj : JSquare q J) (hs : Stable J S)
    (he : ∀ x y, Q.B (J x) (J y) = conj (Q.B x y))
    {a : Signs} (ha : a ≤ Q.indices S) (hq : q → bothEven a) :
    ∃ P : Submodule ℂ V, P ≤ S ∧ Stable J P ∧ finrank ℂ P = a.1+a.2 ∧
      Q.indices P = a ∧ Q.rad P = ⊥ := by
  obtain ⟨P,hp,hpJ,hp',hd⟩ := choose_definite hj hs he 1 ha.1 (fun hw ↦ (hq hw).1)
  obtain ⟨T,ht,htJ,ht',he'⟩ := choose_definite hj hs he (-1) ha.2 (fun hw ↦ (hq hw).2)
  have hdis := hp'.disjoint_opposite (T := T) fun _ hx ↦ by
    have h₁ := ht'.nonneg hx
    rw [neg_mul] at h₁
    exact neg_nonneg.mp h₁
  have hf : finrank ℂ (P ⊔ T : Submodule ℂ V) = a.1+a.2 := by rw [dim_sup hdis,hd,he']
  have hr := Q.index_rank (P ⊔ T)
  rw [hf] at hr
  have ha' := hp'.bound (le_sup_left : P ≤ P ⊔ T)
  have hb' := ht'.bound (le_sup_right : T ≤ P ⊔ T)
  refine ⟨P ⊔ T,sup_le hp ht,hpJ.sup htJ,hf,?_,Submodule.finrank_eq_zero.mp (by omega)⟩
  rw [indices,Prod.ext_iff]; dsimp; omega

end Hermitian
end BMSZ.Orbit
