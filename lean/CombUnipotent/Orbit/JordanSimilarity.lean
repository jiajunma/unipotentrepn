import CombUnipotent.Orbit.JordanGraph

/-! # Similarity of nilpotents is equivalent to equality of all power ranks -/

noncomputable section

namespace BMSZ.Orbit.Jordan
open Module LinearMap HalfFlag

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {T : Module.End ℂ V} {U : Module.End ℂ W} {P : Submodule ℂ V} {n m : ℕ} {xs : DualPart}

theorem Head.vanish (h : Head T n P) (ht : T^m = 0) (hn : m ≤ n) (x : P) : x.val = 0 := by
  apply Submodule.disjoint_def.mp h.disjoint _ _ x.prop
  apply lower_small
  rw [mem_ker,pow_eq_zero_of_le hn ht]
  rfl

theorem ranks_of_similar {f : V ≃ₗ[ℂ] W} (hf : ∀ x, U (f x) = f (T x)) (i : ℕ) :
    powerRank T i = powerRank U i := by
  have he : (range (T^i)).map f.toLinearMap = range (U^i) := by
    apply le_antisymm
    · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨_,intertwine_pow (f := f.toLinearMap) hf i x⟩
    · rintro _ ⟨y,rfl⟩
      obtain ⟨x,rfl⟩ := f.surjective y
      exact ⟨_,⟨x,rfl⟩,(intertwine_pow (f := f.toLinearMap) hf i x).symm⟩
  rw [powerRank,powerRank,← he,f.finrank_map_eq]

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

theorem Match.extend (D : Match T U) (ht : T^m = 0) (hu : U^m = 0) :
    ∃ f : V ≃ₗ[ℂ] W, (∀ x, U (f x) = f (T x)) ∧ ∀ n (x : D.H n), f x = D.e n x := by
  let R := D.graph m
  have hl := D.left_onto ht
  have hr := D.right_onto hu
  have hd : finrank ℂ R = finrank ℂ V :=
    le_antisymm (D.dim_graph ht) (finrank_le_finrank_of_surjective hl)
  let l := LinearEquiv.ofBijective (FormGraph.left R)
    ⟨(injective_iff_surjective_of_finrank_eq_finrank hd).mpr hl,hl⟩
  let r := LinearEquiv.ofBijective (FormGraph.right R)
    ⟨(injective_iff_surjective_of_finrank_eq_finrank (hd.trans (D.same_dim hu ht))).mpr hr,hr⟩
  let f := l.symm.trans r
  have he (p : V × W) (hp : p ∈ R) : f p.1 = p.2 := by
    change r (l.symm (l ⟨p,hp⟩)) = r ⟨p,hp⟩
    rw [l.symm_apply_apply]
  refine ⟨f,fun x ↦ ?_,fun i x ↦ ?_⟩
  · obtain ⟨p,rfl⟩ := l.surjective x
    change U (f p.val.1) = f (T p.val.1)
    rw [he _ p.prop]; exact (he _ (D.invariant _ _ p.prop)).symm
  · rcases lt_or_ge i m with h|h
    · exact he _ (D.base h x)
    · rw [(D.left i).vanish ht h x,(D.right i).vanish hu h (D.e i x),map_zero]

theorem similar_of_ranks (ht : IsNilpotent T) (hu : IsNilpotent U)
    (he : ∀ i, powerRank T i = powerRank U i) :
    ∃ f : V ≃ₗ[ℂ] W, ∀ x, U (f x) = f (T x) := by
  choose H hh using exists_head T
  choose K hk using exists_head U
  have hc (i : ℕ) : column T i = column U i := by
    have h₁ := rank_step T i
    rw [he,he] at h₁
    have h₂ := rank_step U i
    omega
  have hd (i : ℕ) : finrank ℂ (H i) = finrank ℂ (K i) := by
    have h₁ := (hh i).dim
    have h₂ := (hk i).dim
    rw [hc,hc] at h₁
    omega
  let D : Match T U := ⟨H,K,hh,hk,fun i ↦ LinearEquiv.ofFinrankEq _ _ (hd i)⟩
  obtain ⟨a,ha⟩ := ht
  obtain ⟨b,hb⟩ := hu
  obtain ⟨f,hf,_⟩ := D.extend (m := a+b) (pow_eq_zero_of_le (by omega) ha)
    (pow_eq_zero_of_le (by omega) hb)
  exact ⟨f,hf⟩

theorem similar_iff (ht : HasColumns T xs) :
    (∃ f : V ≃ₗ[ℂ] W, ∀ x, U (f x) = f (T x)) ↔ HasColumns U xs := by
  constructor
  · rintro ⟨f,hf⟩ i
    exact (ranks_of_similar hf i).symm.trans (ht i)
  · intro hu
    exact similar_of_ranks ht.nilpotent hu.nilpotent (fun i ↦ (ht i).trans (hu i).symm)

end BMSZ.Orbit.Jordan
