import CombUnipotent.Specht.SpechtSums

/-! # The symmetric group model for induction with a row factor -/

noncomputable section

namespace BMSZ.Counting.Pieri
open OAI.Saxl Finset
open scoped Classical
variable {P Q R S : YoungDiagram} {a b n : ℕ}

open Equiv Representation
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (i : Fin a ↪ Fin n) (σ : Representation ℂ (Perm (Fin a)) V)
  (ρ : Representation ℂ (Perm (Fin n)) W)

/-- Functions on the group, covariant on the left under the permutations
preserving the given set. The complementary factor acts trivially. -/
def covariant : Submodule ℂ (Perm (Fin n) → V) where
  carrier := {F | ∀ (g : Perm (Fin n)) (h : Perm (Fin a)),
    (∀ k, g (i k) = i (h k)) → ∀ r, F (g*r) = σ h (F r)}
  zero_mem' := by intro g h _ r; exact (map_zero _).symm
  add_mem' {F H} hF hH := by
    intro g h he r
    exact (congrArg₂ (· + ·) (hF g h he r) (hH g h he r)).trans (map_add _ _ _).symm
  smul_mem' c F hF := by
    intro g h he r
    exact (congrArg (c • ·) (hF g h he r)).trans (map_smul _ c _).symm

def addRow : Representation ℂ (Perm (Fin n)) (covariant i σ) where
  toFun s :=
    { toFun F := ⟨fun r ↦ F.val (r*s),by
        intro g h he r
        dsimp only
        rw [mul_assoc]
        exact F.property g h he _⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  map_one' := by
    apply LinearMap.ext
    intro F
    exact Subtype.ext (funext fun r ↦ congrArg F.val (mul_one r))
  map_mul' g h := by
    apply LinearMap.ext
    intro F
    exact Subtype.ext (funext fun r ↦ congrArg F.val (mul_assoc r g h).symm)

abbrev Choice (n a : ℕ) := {s : Finset (Fin n) // s.card = a}

theorem frame_exists (s : Choice n a) : ∃ r : Perm (Fin n), ∀ k, r (i k) ∈ s.val := by
  let f : Fin a ≃ s.val := (Fintype.equivFinOfCardEq (by simp [s.property])).symm
  obtain ⟨r,h⟩ := Perm.exists_extending_pair i (fun k ↦ (f k).val)
    i.injective (Subtype.val_injective.comp f.injective)
  exact ⟨r,fun k ↦ (h k).symm ▸ (f k).property⟩

def frame (s : Choice n a) := (frame_exists i s).choose

theorem factor (g : Perm (Fin n)) :
    ∃ (s : Choice n a) (h : Perm (Fin a)), ∀ k, (g * frame i s) (i k) = i (h k) := by
  let s : Choice n a := ⟨univ.map (i.trans g.symm.toEmbedding),by simp⟩
  have ha (k) : ∃ j, (g * frame i s) (i k) = i j := by
    obtain ⟨j,_,hj⟩ := mem_map.mp ((frame_exists i s).choose_spec k)
    refine ⟨j,?_⟩
    change g.symm (i j) = frame i s (i k) at hj
    rw [Perm.mul_apply,← hj,g.apply_symm_apply]
  choose f hf using ha
  have hi : Function.Injective f := fun x y he ↦
    i.injective ((g * frame i s).injective ((hf x).trans
      ((congrArg i he).trans (hf y).symm)))
  exact ⟨s,Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi),hf⟩

def readFrames : covariant i σ →ₗ[ℂ] (Choice n a → V) where
  toFun F s := F.val (frame i s)⁻¹
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem read_injective : Function.Injective (readFrames i σ) := by
  intro F H he
  apply Subtype.ext
  funext g
  obtain ⟨s,h,hs⟩ := factor i g
  have e : F.val (frame i s)⁻¹ = H.val (frame i s)⁻¹ := congrFun he s
  have hx := F.property _ h hs (frame i s)⁻¹
  rw [e,← H.property _ h hs,mul_inv_cancel_right] at hx
  exact hx

theorem dim_subset [FiniteDimensional ℂ V] :
    Module.finrank ℂ (covariant i σ) ≤ n.choose a * Module.finrank ℂ V := by
  have h := LinearMap.finrank_le_finrank_of_injective (read_injective i σ)
  simpa only [Module.finrank_pi_fintype, sum_const,card_univ,smul_eq_mul,Choice,
    Fintype.card_finset_len,Fintype.card_fin] using h

end BMSZ.Counting.Pieri
