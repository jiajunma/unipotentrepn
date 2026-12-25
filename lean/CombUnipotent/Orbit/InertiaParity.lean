import CombUnipotent.Orbit.InertiaMap

/-! # Positive and negative indices in the presence of a real or quaternionic structure -/

noncomputable section

namespace BMSZ.Orbit.Hermitian

open LinearMap Module
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {Q : Hermitian V}
  {S P : Submodule ℂ V} {δ : ℝ} {J : V →ₗ⋆[ℂ] V}

def Stable (J : V →ₗ⋆[ℂ] V) (S : Submodule ℂ V) := ∀ x ∈ S, J x ∈ S

theorem Stable.sup {T : Submodule ℂ V} (h : Stable J S) (g : Stable J T) :
    Stable J (S ⊔ T) := by
  intro x hx
  obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  exact Submodule.add_mem_sup (h v hv) (g w hw)

theorem Stable.pair (hj : ∀ x, J (J x) = -x) (x : V) :
    Stable J (ℂ ∙ x ⊔ ℂ ∙ J x) := by
  intro v hv
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hv
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hy
  obtain ⟨d,rfl⟩ := Submodule.mem_span_singleton.mp hz
  rw [map_add,map_smulₛₗ,map_smulₛₗ,hj,add_comm]
  exact Submodule.add_mem_sup
    (Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.mem_span_singleton_self _)))
    (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

theorem Stable.perp (h : Stable J P) (hj : ∀ x, J (J x) = -x)
    (he : ∀ x y, Q.B (J x) (J y) = conj (Q.B x y)) : Stable J (Q.perp P) := by
  intro x hx y hy
  have hz := he x (J y)
  rw [hj,hx _ (h y hy),map_zero,show -y = (-1 : ℂ) • y by simp,Q.smul_right] at hz
  simpa using hz

variable [FiniteDimensional ℂ V]

theorem exchange_le (δ : ℝ) (hs : Stable J S) (he : ∀ x, Q.val (J x) = -Q.val x) :
    Q.index δ S ≤ Q.index (-δ) S := by
  obtain ⟨f,hf,hp⟩ := (Q.frame_spec δ S).1
  let K : (Fin (Q.index δ S) → ℂ) ≃ₗ⋆[ℂ] (Fin (Q.index δ S) → ℂ) := starLinearEquiv ℂ
  let g : (Fin (Q.index δ S) → ℂ) →ₗ[ℂ] V := J.comp (f.comp K.toLinearMap)
  refine (Q.frame_spec (-δ) S).2 ⟨g,fun z ↦ hs _ (hf (K z)),fun z hz ↦ ?_⟩
  change 0 < -δ * Q.val (J (f (K z)))
  rw [he,neg_mul_neg]
  exact hp _ (fun he' ↦ hz (K.injective (by rw [map_zero]; exact he')))

theorem exchange (hs : Stable J S) (he : ∀ x, Q.val (J x) = -Q.val x) :
    Q.index 1 S = Q.index (-1) S :=
  le_antisymm (exchange_le _ hs he) (by simpa using exchange_le (-1) hs he)

theorem Definite.of_perp_nonpos (h : Q.Definite δ P) (hp : P ≤ S)
    (hn : ∀ x ∈ S ⊓ Q.perp P, δ * Q.val x ≤ 0) : finrank ℂ P = Q.index δ S := by
  have he := congrArg (fun M : Submodule ℂ V ↦ finrank ℂ M) (h.split hp)
  have ho : P ≤ Q.perp (S ⊓ Q.perp P) := perp_comm.mpr inf_le_right
  rw [dim_sup (h.disjoint ho)] at he
  obtain ⟨D,hd,hh,hm⟩ := Q.index_witness δ S
  have hi := Submodule.finrank_mono (sup_le hd (inf_le_left : S ⊓ Q.perp P ≤ S))
  rw [dim_sup (hh.disjoint_opposite hn)] at hi
  exact le_antisymm (h.bound hp) (by omega)

/-- A maximal J-stable definite subspace exists by the dimension bound. -/
theorem stable_maximum (Q : Hermitian V) (J : V →ₗ⋆[ℂ] V) (δ : ℝ) (S : Submodule ℂ V) :
    ∃ P : Submodule ℂ V, P ≤ S ∧ Q.Definite δ P ∧ Stable J P ∧
      ∀ T : Submodule ℂ V, T ≤ S → Q.Definite δ T → Stable J T → finrank ℂ T ≤ finrank ℂ P := by
  classical
  let p (n : ℕ) := ∃ P : Submodule ℂ V, P ≤ S ∧ Q.Definite δ P ∧ Stable J P ∧ finrank ℂ P = n
  have hz : p 0 := ⟨⊥,bot_le,fun _ h hn ↦ False.elim (hn h),
    fun x hx ↦ by rw [show x = 0 from hx,map_zero]; exact Submodule.zero_mem _,finrank_bot _ _⟩
  obtain ⟨P,hp,hd,hj,he⟩ := Nat.findGreatest_spec (P := p) (Nat.zero_le (finrank ℂ S)) hz
  refine ⟨P,hp,hd,hj,fun T ht hu hs ↦ ?_⟩
  rw [he]
  exact Nat.le_findGreatest (Submodule.finrank_mono ht) ⟨T,ht,hu,hs,rfl⟩

/-- Quaternionic multiplication preserves each index separately.
Adjoining the plane of x and Jx shows that a maximal stable definite
subspace is already maximal among all definite subspaces. -/
theorem stable_index (δ : ℝ) (hs : Stable J S) (hj : ∀ x, J (J x) = -x)
    (he : ∀ x y, Q.B (J x) (J y) = conj (Q.B x y)) (ho : ∀ x, Q.B x (J x) = 0) :
    ∃ P : Submodule ℂ V, P ≤ S ∧ Q.Definite δ P ∧ Stable J P ∧ finrank ℂ P = Q.index δ S := by
  obtain ⟨P,hp,hd,hjP,hm⟩ := Q.stable_maximum J δ S
  refine ⟨P,hp,hd,hjP,hd.of_perp_nonpos hp ?_⟩
  intro x hx
  by_contra! hpos
  have hpos' : 0 < δ * Q.val (J x) := by rw [val,he,Complex.conj_re]; exact hpos
  have hl : ℂ ∙ x ⊔ ℂ ∙ J x ≤ S ⊓ Q.perp P := by
    apply sup_le
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx)
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        ⟨hs x hx.1,hjP.perp hj he _ hx.2⟩)
  have horth : ℂ ∙ x ≤ Q.perp (ℂ ∙ J x) := by
    apply Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
    intro y hy
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [Q.smul_right,ho,mul_zero]
  have hplane := (Definite.span hpos).sum (Definite.span hpos') horth
  have hh := hd.sum hplane (perp_comm.mpr (hl.trans inf_le_right))
  have hb := hm _ (sup_le hp (hl.trans inf_le_left)) hh (hjP.sup (Stable.pair hj x))
  have hu := Submodule.eq_of_le_of_finrank_le le_sup_left hb
  have hxP : x ∈ P := by
    rw [hu]
    exact Submodule.mem_sup_right (Submodule.mem_sup_left (Submodule.mem_span_singleton_self x))
  simp [val,hx.2 _ hxP] at hpos

end BMSZ.Orbit.Hermitian
