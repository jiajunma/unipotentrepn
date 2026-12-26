import CombUnipotent.Specht.CoindCosets
import CombUnipotent.Specht.CutBranch

/-! # The signed Weyl group model for arbitrary ordered bipartitions -/

noncomputable section

namespace BMSZ.Counting.Wreath
open Equiv Representation Module Finset
open scoped Classical TensorProduct

open SignedPerm Roots Sum
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {V : Type} [AddCommGroup V] [Module ℂ V]
  (e : I ⊕ J ≃ K) (ρ : Representation ℂ (Perm I × Perm J) V)

/-- Extend across independent coordinate signs by the product on the second block. -/
def promote : Representation ℂ (SignedPerm I × SignedPerm J) V :=
  twist (parity.comp (MonoidHom.snd (SignedPerm I) (SignedPerm J)))
    (ρ.comp (project.prodMap project))

omit [Fintype I] in
theorem promote_char (x : SignedPerm I × SignedPerm J) :
    (promote ρ).character x = parity x.2 * ρ.character (x.1.π,x.2.π) := by
  rw [promote,char_twist]
  rfl

/-- The inducing representation can be an arbitrary representation of the
two symmetric groups. A pair of Specht modules gives the bipartition model. -/
def bi : Representation ℂ (SignedPerm K) (coindV (block e) (promote ρ)) :=
  coind (block e) (promote ρ)

def atColor (m : Colors K (Fintype.card J)) (g : SignedPerm K) :=
  cosetTerm (block e) (promote ρ) g (permute (move e m))

theorem bi_character [FiniteDimensional ℂ V] (g : SignedPerm K) :
    (bi e ρ).character g = ∑ m, atColor e ρ m g :=
  character_cosets _ _ (fun m ↦ permute (move e m)) (signedOrbit e) (fun _ _ ↦ rfl) g

/-- Any representative of the same ordered coloring gives the same term. -/
theorem at_rep (m : Colors K (Fintype.card J)) (g a : SignedPerm K)
    (ha : coloring e ∘ a.π.symm = m.val) :
    atColor e ρ m g = cosetTerm (block e) (promote ρ) g a := by
  obtain ⟨⟨r,x⟩,rfl⟩ := (signedOrbit e).surjective a
  have he : r = m := (moved_block e r x).symm.trans (Subtype.ext ha)
  subst r
  exact (coset_change (block e) (promote ρ) g _ x).symm

theorem at_standard (m : Colors K (Fintype.card J)) (h : m.val = coloring e)
    (x : SignedPerm I × SignedPerm J) :
    atColor e ρ m (block e x) = parity x.2 * ρ.character (x.1.π,x.2.π) := by
  rw [at_rep e ρ _ _ 1 (by exact h.symm),
    term_eval _ _ (block_inj e) _ _ x (by simp),promote_char]

omit [Fintype I] [Fintype J] [Fintype K] in
theorem block_identity {x : SignedPerm I × SignedPerm J} (h : (block e x).π = 1) :
    x.1.π = 1 ∧ x.2.π = 1 := by
  constructor
  · refine Equiv.ext fun i ↦ inl.inj (e.injective ?_)
    rw [← block_left e x i,h]
    rfl
  · refine Equiv.ext fun j ↦ inr.inj (e.injective ?_)
    rw [← block_right e x j,h]
    rfl

omit [Fintype K] in
theorem coset_smul {g d a : SignedPerm K} (y : SignedPerm I × SignedPerm J)
    (he : a * block e y = d*a) (hp : (block e y).π = 1) :
    cosetTerm (block e) (promote ρ) (g*d) a =
      cosetTerm (block e) (promote ρ) g a * parity y.2 := by
  let := Fintype.ofFinite (SignedPerm I × SignedPerm J)
  rw [term_sum,term_sum,sum_mul]
  symm
  refine Fintype.sum_equiv (Equiv.mulRight y) _ _ ?_
  intro x
  change _ = if a * block e (x*y) = g*d*a then (promote ρ).character (x*y) else 0
  rw [map_mul,← mul_assoc,mul_assoc g,← he,← mul_assoc,mul_left_inj]
  split
  · obtain ⟨h₁,h₂⟩ := block_identity e hp
    simp only [promote_char,Prod.snd_mul,Prod.fst_mul,map_mul,mul_perm,h₁,h₂,mul_one]
    ring
  · rw [zero_mul]

theorem at_sign (m : Colors K (Fintype.card J)) (g d : SignedPerm K) (hd : d.π = 1) :
    atColor e ρ m (g*d) = atColor e ρ m g * phase m.val d := by
  let a := permute (move e m)
  have hp : (a⁻¹*d*a).π = 1 := by simp [hd]
  obtain ⟨y,hy⟩ := (block_range e (a⁻¹*d*a)).mpr (by intro i; rw [hp]; rfl)
  have he : a * block e y = d*a := by rw [hy,← mul_assoc,mul_inv_cancel_left]
  have hphase : parity y.2 = phase m.val d := by
    rw [← phase_block e,hy,phase_mul,phase_mul]
    simp only [a,← map_inv,phase_permute,permute_perm,moved,one_mul,mul_one]
  rw [← hphase]
  exact coset_smul _ _ y he (hy ▸ hp)

theorem at_support (m : Colors K (Fintype.card J)) (g : SignedPerm K)
    (hn : ¬ Fixes m.val g.π) : atColor e ρ m g = 0 := by
  refine term_zero _ _ _ _ ?_
  intro x he
  refine hn ?_
  rw [← moved e m]
  intro k
  obtain ⟨j,rfl⟩ := (move e m).surjective k
  have hx : move e m ((block e x).π j) = g.π (move e m j) :=
    congrArg (fun h ↦ h.π j) he
  rw [← hx,Function.comp_apply,Function.comp_apply,symm_apply_apply,symm_apply_apply]
  exact block_fixes e x j

end BMSZ.Counting.Wreath
