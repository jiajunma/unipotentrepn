import CombUnipotent.Orbit.InertiaRank

/-!
# Transport of inertia

Indices pull back unchanged along a surjection. A pair of orthogonal
subspaces bounds the indices on the full space, including the radical
contribution needed for the kernel of a nilpotent operator.
-/

noncomputable section

namespace BMSZ.Orbit.Hermitian

open Module LinearMap

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] {Q : Hermitian V} {G : Hermitian W}
  {S P R T : Submodule ℂ V} {δ : ℝ}

theorem monotone {A : Submodule ℂ W} (δ : ℝ) (f : V →ₗ[ℂ] W)
    (hs : ∀ x ∈ S, f x ∈ A) (he : ∀ x ∈ S, Q.val x = G.val (f x)) :
    Q.index δ S ≤ G.index δ A := by
  obtain ⟨g,hg,hp⟩ := (Q.frame_spec δ S).1
  refine (G.frame_spec δ A).2 ⟨f.comp g,fun z ↦ hs _ (hg z),?_⟩
  intro z hz
  rw [comp_apply,← he _ (hg z)]
  exact hp _ hz

theorem pullback (δ : ℝ) (f : V →ₗ[ℂ] W) (he : ∀ v, Q.val v = G.val (f v)) :
    Q.index δ ⊤ = G.index δ (range f) := by
  apply le_antisymm (monotone (A := range f) δ f (fun x _ ↦ ⟨x,rfl⟩) (fun x _ ↦ he x))
  obtain ⟨g,hg⟩ := (f.rangeRestrict).exists_rightInverse_of_surjective (range_rangeRestrict f)
  obtain ⟨l,hl,hp⟩ := (G.frame_spec δ (range f)).1
  refine (Q.frame_spec δ ⊤).2 ⟨g.comp (l.codRestrict (range f) hl),fun _ ↦ trivial,?_⟩
  intro z hz
  have hl' : f (g ((l.codRestrict (range f) hl) z)) = l z :=
    congrArg Subtype.val (LinearMap.congr_fun hg _)
  rw [comp_apply,he,hl']
  exact hp _ hz

theorem orthogonal_bound (δ : ℝ) (ho : P ≤ Q.perp T) (hp : P ≤ S) (ht : T ≤ S) :
    Q.index δ S + Q.index (-δ) P + Q.index (-δ) T + finrank ℂ (Q.rad P) ≤
      finrank ℂ S := by
  obtain ⟨A,ha,ha',hA⟩ := Q.index_witness δ S
  obtain ⟨B,hb,hb',hB⟩ := Q.index_witness (-δ) P
  obtain ⟨D,hd,hd',hD⟩ := Q.index_witness (-δ) T
  have hBD := hb.trans (ho.trans (Q.perp_mono hd))
  have hsum := hb'.sum hd' hBD
  have hr : Q.rad P ≤ Q.perp P := inf_le_right
  have hr' : Q.rad P ≤ P := inf_le_left
  have hbr : B ⊔ D ≤ Q.perp (Q.rad P) :=
    perp_comm.mpr (by
      rw [perp_sup]
      exact le_inf (hr.trans (Q.perp_mono hb))
        (hr'.trans (ho.trans (Q.perp_mono hd))))
  have he := definite_bound ha' hsum (hr.trans (Q.perp_mono hr')) hbr
    (sup_le ha (sup_le (sup_le (hb.trans hp) (hd.trans ht)) (hr'.trans hp)))
  rwa [dim_sup (hb'.disjoint hBD),hA,hB,hD,← add_assoc] at he

/-- A useful signature identity. The two dimension hypotheses say
that the rank defect is twice the number of hyperbolic pairs and that
they are detected by the radical of P. -/
theorem orthogonal_indices (ho : P ≤ Q.perp T) (hp : P ≤ S) (ht : T ≤ S)
    {k : ℕ}
    (hd : finrank ℂ (Q.rad P) = finrank ℂ (Q.rad S) + k)
    (hr : finrank ℂ S + finrank ℂ (Q.rad P) + finrank ℂ (Q.rad T) =
      finrank ℂ P + finrank ℂ T + finrank ℂ (Q.rad S) + 2*k) :
    Q.indices S = Q.indices P + Q.indices T + (k,k) := by
  have hs := Q.index_rank S
  have hu := Q.index_rank P
  have hv := Q.index_rank T
  have h₁ := orthogonal_bound 1 ho hp ht
  have h₂ := orthogonal_bound (-1) ho hp ht
  rw [neg_neg] at h₂
  simp only [indices,Prod.mk_add_mk,Prod.mk.injEq]
  omega

end BMSZ.Orbit.Hermitian
