import CombUnipotent.Cartans.RealParameterOrbitProjection

/-! # Forgetting the Cartan action in Counting Lemma 4.9 -/

noncomputable section

namespace BMSZ.Counting.Continuation.Wall
open BMSZ.Theory.Annihilator
open scoped Classical Pointwise

open Module Representation

variable {G I K T V W : Type} [Group G] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ G V} {τ : Representation ℂ G W}
  {b : Basis I ℂ V} {c : Basis K ℂ W}

/-- Forgetting sends the regular simple with Cartan character Γ to
dim(Γ) copies of the simple with its highest weight. -/
structure Forget (ρ : Representation ℂ G V) (τ : Representation ℂ G W)
    (b : Basis I ℂ V) (c : Basis K ℂ W) (t : I → T) (a : I → K) where
  stable : Preserves ρ b t
  map : ρ.IntertwiningMap τ
  dim : I → ℕ
  nz (i : I) : dim i ≠ 0
  value (i : I) : map (b i) = (dim i : ℂ) • c (a i)

namespace Forget

variable {t : I → T} {a : I → K} (F : Forget ρ τ b c t a)

def part (e : T) : ρ.IntertwiningMap τ := F.map.comp (selector F.stable e)

theorem value_part (e : T) (i : I) :
    F.part e (b i) = if t i = e then (F.dim i : ℂ) • c (a i) else 0 := by
  rw [part,IntertwiningMap.comp_apply,selector_basis]
  by_cases h : t i = e <;> simp [h,F.value]

theorem coordinate (h : Function.Injective fun i ↦ (t i,a i)) (i : I) (x : V) :
    c.repr (F.part (t i) x) (a i) = (F.dim i : ℂ) * b.repr x i := by
  have he : c.coord (a i) ∘ₗ (F.part (t i)).toLinearMap = (F.dim i : ℂ) • b.coord i := by
    apply b.ext
    intro j
    change c.coord (a i) (F.part (t i) (b j)) = _
    rw [F.value_part]
    by_cases q : t j = t i
    · have u : a j = a i ↔ j = i := ⟨fun p ↦ h (Prod.ext q p),fun p ↦ p ▸ rfl⟩
      by_cases p : j = i
      · subst j
        simp [Basis.coord_apply]
      · simp [q,Basis.coord_apply,p,mt u.mp p]
    · have u : j ≠ i := fun p ↦ q (p ▸ rfl)
      simp [q,Basis.coord_apply,u]
  exact LinearMap.congr_fun he x

theorem maps (e : T) (S : Set K) (x : V) (hx : x ∈ basal b (a ⁻¹' S)) :
    F.part e x ∈ basal c S := by
  change x ∈ Submodule.span ℂ (b '' (a ⁻¹' S)) at hx
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨i,hi,rfl⟩ := h
    rw [F.value_part]
    split
    · exact Submodule.smul_mem _ _ (basic c hi)
    · exact Submodule.zero_mem _
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h k => rw [map_add]; exact Submodule.add_mem _ h k
  | smul a _ _ h => rw [map_smul]; exact Submodule.smul_mem _ a h

def copies [Finite I] (h : Function.Injective fun i ↦ (t i,a i)) : Copies ρ τ where
  E := Set.range t
  part e := F.part e.val
  separates x y he := by
    apply b.ext_elem
    intro i
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (F.nz i) : (F.dim i : ℂ) ≠ 0)
    rw [← F.coordinate h,← F.coordinate h,he ⟨t i,i,rfl⟩]

end Forget

namespace Borel

variable {Q A H Y : Type} [AddCommGroup Q] [AddCommGroup A]
  [AddCommGroup H] [AddAction Q Y] (D : Borel Q A H Y K) [Finite D.Label]
  {d : Basis D.Label ℂ V}

def lemma_4_9 (F : Forget ρ τ d c D.orbit Sigma.fst) : Copies ρ τ :=
  F.copies D.orbit_injective

theorem restricted (F : Forget ρ τ d c D.orbit Sigma.fst) (S : Set K)
    (e : (D.lemma_4_9 F).E) (x : V) (hx : x ∈ basal d (Sigma.fst ⁻¹' S)) :
    (D.lemma_4_9 F).part e x ∈ basal c S :=
  F.maps _ S x hx

end Borel

end BMSZ.Counting.Continuation.Wall
