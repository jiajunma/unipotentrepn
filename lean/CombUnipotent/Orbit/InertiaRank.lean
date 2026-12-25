import CombUnipotent.Orbit.Hermitian

/-! # Rank and inertia of a possibly degenerate Hermitian form -/

noncomputable section

namespace BMSZ.Orbit.Hermitian

open LinearMap Module
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {Q : Hermitian V}
  {S P R T : Submodule ℂ V} {δ : ℝ}

theorem perp_comm : P ≤ Q.perp T ↔ T ≤ Q.perp P :=
  ⟨fun h _ ht _ hp ↦ Q.swap_zero (h hp _ ht), fun h _ hp _ ht ↦ Q.swap_zero (h ht _ hp)⟩

theorem perp_mono (Q : Hermitian V) (h : P ≤ S) : Q.perp S ≤ Q.perp P :=
  fun _ hx _ hy ↦ hx _ (h hy)

theorem perp_sup (Q : Hermitian V) (P T : Submodule ℂ V) :
    Q.perp (P ⊔ T) = Q.perp P ⊓ Q.perp T := by
  apply le_antisymm (le_inf (Q.perp_mono le_sup_left) (Q.perp_mono le_sup_right))
  intro x hx y hy
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hy
  rw [Q.add_right,hx.1 _ hu,hx.2 _ hv,add_zero]

theorem isotropic (h : ∀ x ∈ P, Q.val x = 0) : P ≤ Q.perp P := by
  have hr (x : V) (hx : x ∈ P) (y : V) (hy : y ∈ P) : (Q.B x y).re = 0 := by
    have he := h _ (P.add_mem hx hy)
    simp only [val,Q.add,Q.add_right,Complex.add_re,← Q.herm x y,Complex.conj_re] at he
    change (Q.B x x).re + (Q.B x y).re + ((Q.B x y).re + (Q.B y y).re) = 0 at he
    have hx' := h x hx
    have hy' := h y hy
    unfold val at hx' hy'
    linarith
  intro x hx y hy
  apply Complex.ext (hr _ hx _ hy)
  have hi := hr _ (P.smul_mem Complex.I hx) _ hy
  simpa only [Q.smul,Complex.I_mul_re,neg_eq_zero,Complex.zero_im] using hi

theorem Definite.disjoint_opposite (h : Q.Definite δ P) (ht : ∀ x ∈ T, δ * Q.val x ≤ 0) :
    Disjoint P T := by
  apply Submodule.disjoint_def.mpr
  intro x hx hy
  by_contra hn
  exact (h _ hx hn).not_ge (ht _ hy)

variable [FiniteDimensional ℂ V]

theorem dim_sup (h : Disjoint P T) : finrank ℂ (P ⊔ T : Submodule ℂ V) =
    finrank ℂ P + finrank ℂ T := by
  have hd := Submodule.finrank_sup_add_finrank_inf_eq P T
  rwa [h.eq_bot,finrank_bot,add_zero] at hd

theorem perp_bound (Q : Hermitian V) (S P : Submodule ℂ V) :
    finrank ℂ S ≤ finrank ℂ P + finrank ℂ (S ⊓ Q.perp P : Submodule ℂ V) := by
  let b := finBasis ℂ P
  let f : V →ₗ[ℂ] (Fin (finrank ℂ P) → ℂ) := LinearMap.pi fun i ↦ Q.left (b i)
  have hk : ker f = Q.perp P := by
    ext x
    rw [mem_ker]
    constructor
    · intro hx
      have he : (Q.left x).domRestrict P = 0 := by
        apply b.ext
        intro i
        exact Q.swap_zero (congrFun hx i)
      intro y hy
      exact Q.swap_zero (LinearMap.congr_fun he ⟨y,hy⟩)
    · intro hx
      exact funext fun i ↦ hx _ (b i).property
  have hdim := Parabolic.dim_image S f
  rw [hk,inf_comm] at hdim
  have hb := Submodule.finrank_le (S.map f)
  rw [finrank_pi,Fintype.card_fin] at hb
  omega

theorem Definite.split (h : Q.Definite δ P) (hp : P ≤ S) :
    P ⊔ (S ⊓ Q.perp P) = S := by
  have ho : P ≤ Q.perp (S ⊓ Q.perp P) := perp_comm.mpr inf_le_right
  apply Submodule.eq_of_le_of_finrank_le (sup_le hp inf_le_left)
  rw [dim_sup (h.disjoint ho)]
  exact Q.perp_bound _ _

theorem Definite.maximal (h : Q.Definite δ P) (hp : P ≤ S) (hd : finrank ℂ P = Q.index δ S)
    {x : V} (hx : x ∈ S ⊓ Q.perp P) : δ * Q.val x ≤ 0 := by
  by_contra! hpos
  have hl : ℂ ∙ x ≤ S ⊓ Q.perp P := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx)
  have he := h.sum (Definite.span hpos) (perp_comm.mpr (hl.trans inf_le_right))
  have hb := he.bound (sup_le hp (hl.trans inf_le_left))
  have hg : x ∉ P := fun hp' ↦ hpos.ne' (by simp [val,hx.2 _ hp'])
  have hlt : P < P ⊔ ℂ ∙ x := lt_of_le_not_ge le_sup_left
    (fun hle ↦ hg (hle (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))))
  have := Submodule.finrank_lt_finrank_of_lt hlt
  omega

/-- Opposite signs plus any isotropic space orthogonal to the
second sign cannot exceed the ambient dimension. -/
theorem definite_bound (hp : Q.Definite δ P) (ht : Q.Definite (-δ) T)
    (hR : R ≤ Q.perp R) (ho : T ≤ Q.perp R) (hle : P ⊔ (T ⊔ R) ≤ S) :
    finrank ℂ P + finrank ℂ T + finrank ℂ R ≤ finrank ℂ S := by
  have hd : Disjoint P (T ⊔ R) := by
    apply hp.disjoint_opposite
    intro v hv
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hv
    have he := ht.nonneg hx
    rw [neg_mul] at he
    rw [Q.val_add (ho hx y hy),show Q.val y = 0 by simp [val,hR hy _ hy],add_zero]
    exact neg_nonneg.mp he
  have he := Submodule.finrank_mono hle
  rwa [dim_sup hd,dim_sup (ht.disjoint ho),← add_assoc] at he

theorem index_rank_le (Q : Hermitian V) (S : Submodule ℂ V) :
    Q.index 1 S + Q.index (-1) S + finrank ℂ (Q.rad S) ≤ finrank ℂ S := by
  obtain ⟨P,hp,hp',hd⟩ := Q.index_witness 1 S
  obtain ⟨T,ht,ht',he⟩ := Q.index_witness (-1) S
  rw [← hd,← he]
  exact definite_bound hp' ht' (inf_le_right.trans (Q.perp_mono inf_le_left))
    (perp_comm.mpr (inf_le_right.trans (Q.perp_mono ht)))
    (sup_le hp (sup_le ht inf_le_left))

theorem index_rank (Q : Hermitian V) (S : Submodule ℂ V) :
    Q.index 1 S + Q.index (-1) S + finrank ℂ (Q.rad S) = finrank ℂ S := by
  apply le_antisymm (Q.index_rank_le S)
  obtain ⟨P,hp,hp',hd⟩ := Q.index_witness 1 S
  let U := S ⊓ Q.perp P
  obtain ⟨T,ht,ht',he⟩ := Q.index_witness (-1) U
  let L := U ⊓ Q.perp T
  have hi : L ≤ Q.perp L := by
    apply isotropic
    intro x hx
    have ha := hp'.maximal hp hd hx.1
    have hb := ht'.maximal ht he hx
    linarith
  have hr : L ≤ Q.rad S := by
    refine le_inf (le_trans inf_le_left inf_le_left) ?_
    have hs : S = P ⊔ (T ⊔ L) := by rw [show T ⊔ L = U from ht'.split ht]; exact (hp'.split hp).symm
    rw [hs,perp_sup,perp_sup]
    exact le_inf (le_trans inf_le_left inf_le_right) (le_inf inf_le_right hi)
  have hb := ht'.bound (show T ≤ S from ht.trans inf_le_left)
  have ha := Submodule.finrank_mono hr
  have hu : finrank ℂ S ≤ finrank ℂ P + finrank ℂ U := Q.perp_bound _ _
  have hl : finrank ℂ U ≤ finrank ℂ T + finrank ℂ L := Q.perp_bound _ _
  omega

end BMSZ.Orbit.Hermitian
