import CombUnipotent.AC.Family

/-! # Reading every power rank from independent ends of chains

To certify a row of length n one needs only an element in the kernel that
is in the image of power n-1. A separating linear functional ensures that
the next certificates are independent. The dimension sum forces equality
in all column inequalities.
-/

noncomputable section
namespace BMSZ.AC.Rows
open Module LinearMap Orbit

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {T : Module.End ℂ V}
  {S : V → Prop} {k : ℕ} {s : List ℕ}

def EndAt (T : Module.End ℂ V) (k : ℕ) (x : V) :=
  T x = 0 ∧ x ∈ range (T ^ (k-1))

def Ends (T : Module.End ℂ V) (s : List ℕ) (S : V → Prop) :=
  ∀ j (M : Submodule ℂ V), (∀ x, S x → T x = 0 → x ∈ range (T^j) → x ∈ M) →
    width s j ≤ finrank ℂ M

theorem Ends.nil : Ends T [] S := fun _ _ _ ↦ Nat.zero_le _

variable [FiniteDimensional ℂ V]

theorem Ends.cons (p : V →ₗ[ℂ] ℂ)
    (head : 0 < k → ∃ x, S x ∧ EndAt T k x ∧ p x ≠ 0)
    (tail : Ends T s fun x ↦ S x ∧ p x = 0) : Ends T (k::s) S := by
  intro j M h
  have b := tail j (M ⊓ ker p) fun x hx ht hr ↦ ⟨h x hx.1 ht hr, hx.2⟩
  rw [width_cons]
  split
  · next hj =>
    obtain ⟨x,hx,⟨ht,hr⟩,hp⟩ := head (by omega)
    have hxM := h x hx ht (image_pow_le T (by omega : j ≤ k-1) hr)
    have lt : M ⊓ ker p < M :=
      lt_of_le_not_ge inf_le_left fun he ↦ hp (mem_ker.mp (he hxM).2)
    exact Nat.succ_le_of_lt (b.trans_lt (Submodule.finrank_lt_finrank_of_lt lt))
  · rw [add_zero]
    exact b.trans (Submodule.finrank_mono inf_le_left)

theorem Ends.profile (h : Ends T s fun _ ↦ True) (hd : finrank ℂ V = s.sum) :
    Profile T s := by
  have hb (j) : width s j ≤ column T j :=
    h j (ker T ⊓ range (T^j)) fun _ _ h₁ h₂ ↦ ⟨h₁,h₂⟩
  have hmin (j) : residual s j ≤ powerRank T j := by
    suffices h : ∀ k i, s.sum ≤ i + k → residual s i ≤ powerRank T i by
      exact h s.sum j (by omega)
    intro k
    induction k with
    | zero =>
      intro i hi
      rw [add_zero] at hi
      have he : (s.map fun a ↦ a-i) = s.map (fun _ ↦ 0) := by
        apply List.map_congr_left
        intro a ha
        exact Nat.sub_eq_zero_of_le ((List.le_sum_of_mem ha).trans hi)
      simpa [residual, he] using Nat.zero_le (powerRank T i)
    | succ k ih =>
      intro i hi
      rw [residual_step, rank_step]
      exact Nat.add_le_add (hb i) (ih _ (by omega))
  intro j
  induction j with
  | zero => simp [hd, residual]
  | succ j ih =>
    rw [rank_step, residual_step] at ih
    have := hb j
    have := hmin (j+1)
    omega

end BMSZ.AC.Rows
