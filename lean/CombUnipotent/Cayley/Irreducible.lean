import CombUnipotent.Cayley.Invariant

/-! # Irreducibility and highest vectors of the standard module -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

namespace St
open StringSpace

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V} {n : ℕ}

theorem shift_kernel {x : Fin (n+1) → V} (h : shift n x = 0) :
    x = slot 0 (x 0) := by
  funext i
  cases i using Fin.cases
  · simp [slot]
  · next i =>
    have he := congrFun h i.castSucc
    rw [StringSpace.cast] at he
    simp [slot,he]

theorem scalar_kernel {x : Std n} (h : shift n x = 0) : x = x 0 • bin 0 := by
  calc
    x = slot 0 (x 0) := shift_kernel h
    _ = x 0 • bin 0 := by rw [bin,← map_smul,smul_eq_mul,mul_one]

theorem all_bins {p : Std n → Prop} (h : p (bin 0))
    (hf : ∀ (i : Fin n) x, p x → p ((factor i)⁻¹ • lowering n x))
    (j : Fin (n+1)) : p (bin j) := by
  induction j using Fin.induction with
  | zero => exact h
  | succ i ih =>
    have hs := hf i _ ih
    rw [lower_bin,inv_smul_smul₀ (factor_ne i)] at hs
    exact hs

theorem irreducible (W : Submodule ℂ (Std n))
    (hW : ∀ a x, x ∈ W → (triple n).hom a x ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  by_cases h : W = ⊥
  · exact .inl h
  right
  obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have hk : ∃ k, (shift n ^ (k+1)) x = 0 := by
    obtain ⟨k,hk⟩ := (triple n).raising
    change (shift n (V := ℂ))^k = 0 at hk
    exact ⟨k,by rw [pow_succ,hk,zero_mul,LinearMap.zero_apply]⟩
  let k := Nat.find hk
  have hy (m : ℕ) : (shift n ^ m) x ∈ W := by
    induction m with
    | zero => exact hx
    | succ m ih =>
      rw [pow_succ',mul_apply_eq_comp]
      have hm := hW Sl.E _ ih
      rw [map_E] at hm
      exact hm
  have hy' : (shift n ^ k) x ≠ 0 := by
    intro hz
    have min : ∀ m < k, (shift n ^ (m+1)) x ≠ 0 := fun _ hm ↦ Nat.find_min hk hm
    cases hk' : k with
    | zero => rw [hk'] at hz; exact hne hz
    | succ m => rw [hk'] at hz; exact min m (by omega) hz
  have he : shift n ((shift n ^ k) x) = 0 := by
    rw [← mul_apply_eq_comp,← pow_succ']
    exact Nat.find_spec hk
  have hb : bin (0 : Fin (n+1)) ∈ W := by
    let c := (shift n ^ k) x 0
    have hc : c ≠ 0 := by
      intro hz
      apply hy'
      exact (scalar_kernel he).trans (by rw [show (shift n ^ k) x 0 = 0 from hz,zero_smul])
    have hm := W.smul_mem c⁻¹ (hy k)
    rwa [scalar_kernel he,inv_smul_smul₀ hc] at hm
  have hf (i : Fin n) u (hu : u ∈ W) : (factor i)⁻¹ • lowering n u ∈ W := by
    have hw := hW Sl.F u hu
    rw [map_F] at hw
    exact W.smul_mem _ hw
  apply top_unique
  intro u _
  rw [← expand u]
  exact W.sum_mem (fun i _ ↦ W.smul_mem _ (all_bins (p := (· ∈ W)) hb hf i))

theorem neutral_first (n : ℕ) : neutral n (bin 0) = (n:ℂ) • bin 0 := by
  rw [bin,neutral_slot]
  simp [twice]

theorem other_weight {m : ℕ} {x : Fin (m+1) → V} (h : shift m x = 0)
    (hw : neutral m x = (n:ℂ) • x) (hne : m ≠ n) : x = 0 := by
  have hz := congrFun hw 0
  simp only [neutral_apply,twice,Fin.val_zero,Nat.cast_zero,mul_zero,sub_zero,Int.cast_natCast,
    Pi.smul_apply] at hz
  rw [← sub_eq_zero,← sub_smul] at hz
  have he : (m:ℂ)-n ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  exact (shift_kernel h).trans (by rw [(smul_eq_zero.mp hz).resolve_left he,map_zero])

end St

end BMSZ.Cayley
