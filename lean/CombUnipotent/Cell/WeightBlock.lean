import CombUnipotent.Cell.Cut
import CombUnipotent.CountingProof.WeightStabilizer

/-! # The stabilizer of one additional positive weight block -/

namespace BMSZ.Counting.Symbols
open Equiv Finset

noncomputable section
open scoped Classical

open DualPart.Weyl Wreath Wreath.Source

variable {b : Board} {m d : ℕ → ℕ} {N r : ℕ} {P Q : Pair}

open SignedPerm Paired Roots Sum

variable {I J : Type} {v : ℤ} {x : I → ℤ}

theorem constant_stab (hv : 0 < v) (g : SignedPerm J) :
    g ∈ stabilizer (fun _ ↦ v) ↔ ∃ p : Perm J, permute p = g := by
  constructor
  · intro h
    refine ⟨g.π,SignedPerm.ext rfl (funext fun i ↦ ?_)⟩
    have he : (v:ℂ) = g.ε i * v := h i
    have hn : (v:ℂ) ≠ 0 := by exact_mod_cast hv.ne'
    exact mul_right_cancel₀ hn (by rw [permute_sign,one_mul]; exact he)
  · rintro ⟨p,rfl⟩ i
    simp

theorem fixed_abs {g : SignedPerm I} (hg : g ∈ stabilizer x) (i : I) :
    (x (g.π i)).natAbs = (x i).natAbs := by
  have h := hg i
  rcases g.signs i with he|he
  · rw [he,one_mul] at h
    exact congrArg Int.natAbs (by exact_mod_cast h)
  · rw [he,neg_one_mul] at h
    rw [show x (g.π i) = -x i by exact_mod_cast h,Int.natAbs_neg]

variable [Fintype I] [Fintype J]

theorem next_stab (hv : 0 < v) (hx : ∀ i, 0 ≤ x i ∧ x i < v) (g : SignedPerm (I ⊕ J)) :
    g ∈ stabilizer (Sum.elim x (fun _ ↦ v)) ↔
      ∃ k ∈ stabilizer x, ∃ p : Perm J, blocks (k,permute p) = g := by
  constructor
  · intro hg
    have hs : g ∈ lattice (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)) := by
      rintro (i|j)
      · have h := fixed_abs hg (inl i)
        cases he : g.π (inl i) with
        | inl i' => rfl
        | inr j => simp only [he,Sum.elim_inr,Sum.elim_inl] at h; have := hx i; omega
      · have h := fixed_abs hg (inr j)
        cases he : g.π (inr j) with
        | inl i => simp only [he,Sum.elim_inr,Sum.elim_inl] at h; have := hx i; omega
        | inr j' => rfl
    obtain ⟨k,w,rfl⟩ := decompose (p := 0) (q := 1) (fun _ ↦ rfl) (fun _ ↦ rfl) (by decide) hs
    obtain ⟨hk,hw⟩ := (fixes_blocks _ _).mp hg
    obtain ⟨p,rfl⟩ := (constant_stab hv _).mp hw
    exact ⟨k,hk,p,rfl⟩
  · rintro ⟨k,hk,p,rfl⟩
    exact (fixes_blocks _ _).mpr ⟨hk,(constant_stab hv _).mpr ⟨p,rfl⟩⟩

theorem empty_signed (g : SignedPerm (Doubled (Fin 0))) : g = 1 :=
  SignedPerm.ext (Equiv.ext fun i ↦ Fin.elim0 i.1) (funext fun i ↦ Fin.elim0 i.1)

theorem empty_left (g : SignedPerm (Doubled (Fin 0) ⊕ I)) :
    ∃ k : SignedPerm I, blocks (1,k) = g := by
  have h : g ∈ lattice (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)) := by
    rintro (i|j)
    · exact Fin.elim0 i.1
    cases he : g.π (inr j) with
    | inl i => exact Fin.elim0 i.1
    | inr j' => rfl
  obtain ⟨k,w,rfl⟩ := decompose (p := 0) (q := 1) (fun _ ↦ rfl) (fun _ ↦ rfl) (by decide) h
  exact ⟨w,by rw [empty_signed k]⟩

end

end BMSZ.Counting.Symbols
