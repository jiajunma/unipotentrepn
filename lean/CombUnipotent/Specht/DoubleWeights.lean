import CombUnipotent.Specht.DoubleLine
import CombUnipotent.CountingProof.CartanStabilizer

/-! # The extremal row line for an arbitrary signed Cartan representative -/

noncomputable section

namespace BMSZ.Counting.Diagonal
open Equiv SignedPerm Paired OAI.Saxl Finset
open scoped Classical
variable {n : ℕ} {P : YoungDiagram} (t : Tableau n P)

open Representation

abbrev act (t : Tableau n P) := action (spechtRep t) (spechtRep t)

def Weight (x : Letters n → ℤ) : Prop := ∀ a, (x a).natAbs = 2 * row t a + 1

variable {t} {x : Letters n → ℤ} {F : Fibre t}

theorem Weight.nonzero (h : Weight t x) (a : Letters n) : x a ≠ 0 := by
  have ha := h a
  intro he
  simp [he] at ha

theorem Weight.same (h : Weight t x) (p : Perm (Letters n)) :
    (∀ i, (x (p i)).natAbs = (x i).natAbs) ↔ ∀ i, row t (p i) = row t i := by
  apply forall_congr'
  intro i
  rw [h,h]
  omega

theorem row_stabilizer : F ∈ rowFixed t ↔
    ∀ p : Frames n, (∀ i, row t (p i) = row t i) → act t (permute p) F = F := by
  have he (p : Frames n) (s : Frames n) :
      (act t (permute p) F).val (p * s) = F.val s := by
    exact (action_at (permute p) F s).trans (by simp [phase])
  constructor
  · intro h p hp
    apply Subtype.ext
    funext w
    obtain ⟨s,rfl⟩ := (Equiv.mulLeft p).surjective w
    change (act t (permute p) F).val (p * s) = _
    rw [he]
    exact h s (p * s) fun i ↦ (hp (s i)).symm
  · intro h s w hw
    have hp (i : Letters n) : row t ((w * s⁻¹) i) = row t i := by
      simpa using (hw (s⁻¹ i)).symm
    have hc := he (w * s⁻¹) s
    rw [h _ hp,inv_mul_cancel_right] at hc
    exact hc.symm

theorem weight_stabilizer (h : Weight t x) :
    F ∈ rowFixed t ↔ ∀ g ∈ stabilizer x, act t g (act t (signOf x) F) = act t (signOf x) F := by
  rw [row_stabilizer]
  have hc (p : Frames n) :
      act t (signOf x * permute p * (signOf x)⁻¹) (act t (signOf x) F) =
        act t (signOf x) (act t (permute p) F) := by
    rw [← mul_apply_eq_comp,← map_mul,inv_mul_cancel_right,map_mul,mul_apply_eq_comp]
  constructor
  · intro hf g hg
    obtain ⟨hm,he⟩ := (fixes_iff h.nonzero g).mp hg
    rw [he,hc,hf g.π ((h.same g.π).mp hm)]
  · intro hf p hp
    have he := hf _ (conjugate_mem h.nonzero p ((h.same p).mpr hp))
    rw [hc] at he
    exact (act t).apply_bijective _ |>.1 he

theorem row_to_fixed (h : Weight t x) (hf : F ∈ rowFixed t) :
    ∀ g ∈ stabilizer x, act t g (act t (signOf x) F) = act t (signOf x) F :=
  (weight_stabilizer h).mp hf

theorem sign_twice (x : Letters n → ℤ) (F : Fibre t) :
    act t (signOf x) (act t (signOf x) F) = F := by
  rw [← mul_apply_eq_comp,← map_mul,signOf_sq,map_one]; rfl

theorem fixed_to_row (h : Weight t x) (hf : ∀ g ∈ stabilizer x, act t g F = F) :
    act t (signOf x) F ∈ rowFixed t := by
  rw [weight_stabilizer h,sign_twice]
  exact hf

end BMSZ.Counting.Diagonal
