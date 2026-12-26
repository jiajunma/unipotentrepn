import CombUnipotent.CountingProof.PairedPerm
import Mathlib.Tactic.NormNum

/-! # Transversals for the paired Weyl subgroup -/

noncomputable section

namespace BMSZ.Counting.Paired
open Equiv SignedPerm

variable {I : Type*}
  {s : Perm (Doubled I)} {p q : Perm I}

/-- Each half of the ordered frame meets each pair once. -/
def Runs (s : Perm (Doubled I)) (p q : Perm I) :=
  (∀ i, (s (i,false)).1 = p i) ∧ (∀ i, (s (i,true)).1 = q i)

def Transversal (s : Perm (Doubled I)) : Prop := ∃ p q, Runs s p q

namespace Runs

theorem one : Runs (1 : Perm (Doubled I)) 1 1 := ⟨fun _ ↦ rfl,fun _ ↦ rfl⟩

theorem unique (h : Runs s p q) {p' q'} (h' : Runs s p' q') : p = p' ∧ q = q' :=
  ⟨Equiv.ext fun i ↦ (h.1 i).symm.trans (h'.1 i),Equiv.ext fun i ↦ (h.2 i).symm.trans (h'.2 i)⟩

theorem right (h : Runs s p q) (u v : Perm I) : Runs (s * both u v) (p*u) (q*v) :=
  ⟨fun _ ↦ h.1 _,fun _ ↦ h.2 _⟩

theorem left (h : Runs s p q) {g : SignedPerm (Doubled I)}
    {w : Perm I} (hw : ∀ x, (g.π x).1 = w x.1) : Runs (g.π * s) (w*p) (w*q) :=
  ⟨fun i ↦ (hw _).trans (congrArg w (h.1 i)),fun i ↦ (hw _).trans (congrArg w (h.2 i))⟩

theorem switch (h : Runs s p q) : Runs (s * swap I) q p := ⟨h.2,h.1⟩

theorem factor (h : Runs s p q) :
    ∃ t : Perm (Doubled I), permute t ∈ H I ∧ s = t * both p q := by
  refine ⟨s * (both p q)⁻¹,⟨⟨1,?_⟩,fun _ ↦ rfl⟩,by simp⟩
  intro x
  obtain ⟨⟨i,_|_⟩,rfl⟩ := (both p q).surjective x <;>
    rw [permute_perm,Perm.mul_apply,show (both p q)⁻¹ (both p q _) = _ from (both p q).symm_apply_apply _]
  · exact h.1 i
  · exact h.2 i

theorem phase_eq [Fintype I] (h : Runs s p q) (g : H I) :
    phase g.val s = eta g := by
  have hh (i) : g.val.ε (s (i,false)) = g.val.ε (p i,false) := by
    rw [(mem_H.mp g.prop).2 _,h.1]
  simp only [phase,eta_apply,hh]
  exact Equiv.prod_comp p (fun i ↦ g.val.ε (i,false))

end Runs

theorem trans_right (u v : Perm I) : Transversal (s * both u v) ↔ Transversal s := by
  have hi : both u v * both u⁻¹ v⁻¹ = 1 := by
    apply Equiv.ext
    rintro ⟨i,_|_⟩ <;> simp
  constructor
  · rintro ⟨p,q,h⟩
    have h' := h.right u⁻¹ v⁻¹
    rw [mul_assoc,hi,mul_one] at h'
    exact ⟨_,_,h'⟩
  rintro ⟨p,q,h⟩
  exact ⟨_,_,h.right u v⟩

theorem trans_left (g : H I) : Transversal (g.val.π * s) ↔ Transversal s := by
  have ha (g : H I) {t} (h : Transversal t) : Transversal (g.val.π * t) := by
    obtain ⟨p,q,h⟩ := h
    obtain ⟨w,hw⟩ := (mem_H.mp g.prop).1
    exact ⟨_,_,h.left hw⟩
  exact ⟨fun h ↦ by simpa using ha g⁻¹ h,ha g⟩

theorem trans_swap : Transversal (s * swap I) ↔ Transversal s := by
  have ha {t : Perm (Doubled I)} (h : Transversal t) : Transversal (t * swap I) := by
    obtain ⟨p,q,h⟩ := h
    exact ⟨_,_,h.switch⟩
  exact ⟨fun h ↦ by simpa [mul_assoc] using ha h,ha⟩

variable [Fintype I]

theorem phase_even {g : SignedPerm (Doubled I)} (h : g ∈ even (Doubled I)) (s : Perm (Doubled I)) :
    phase g s true = phase g s false := by
  have hh := (phase_prod g s).trans (mem_even.mp h)
  rw [← mul_one (phase g s true),← phase_sq g s false,← mul_assoc,hh,one_mul]

/-- Testing the paired sign changes detects exactly the transverse frames. -/
theorem transversal_iff : Transversal s ↔
    ∀ g : H I, g.val.π = 1 → phase g.val s = eta g := by
  classical
  constructor
  · rintro ⟨p,q,h⟩ g _
    exact h.phase_eq g
  intro h
  have hb (b : Bool) : Function.Bijective (fun i ↦ (s (i,b)).1) := by
    apply Finite.surjective_iff_bijective.mp
    intro j
    by_contra! hj
    let g : H I := ⟨negatePair j,negate_mem j⟩
    have hh : phase g.val s b = -1 := by
      have hk := (h g rfl).trans (eta_negate j)
      cases b
      · exact hk
      · exact (phase_even (H_le g.prop) s).trans hk
    have he : phase g.val s b = 1 := by
      unfold phase
      exact Finset.prod_eq_one fun i _ ↦ ite_eq_right (hj i)
    rw [he] at hh
    norm_num at hh
  exact ⟨Equiv.ofBijective _ (hb false),Equiv.ofBijective _ (hb true),fun _ ↦ rfl,fun _ ↦ rfl⟩

end BMSZ.Counting.Paired
