import CombUnipotent.Howe.TraceDivision

/-!
# The highest order equation after rescaling

Vanishing of a finite word sum is an exact identity before taking
limits. At the top scale every shorter word acquires a strictly
positive power of the parameter.
-/

noncomputable section
namespace BMSZ.Howe.Scale
open Analysis Analysis.Heisenberg.Fourier FourierTransform
open Filter Topology
open scoped Classical SchwartzMap LineDeriv InnerProductSpace

variable {n : ℕ}
open Finset

variable {κ : Type*} {l : Filter κ} {r : κ → ℂ} {m : ℕ}

theorem power_limit (hr : Tendsto r l (𝓝 0)) (h : n ≤ m)
    {u : κ → ℂ} {z : ℂ} (hu : Tendsto (fun i ↦ r i ^ n * u i) l (𝓝 z)) :
    Tendsto (fun i ↦ r i ^ m * u i) l (𝓝 (if n = m then z else 0)) := by
  by_cases e : n = m
  · subst m
    simpa using hu
  have hh := (hr.pow (m-n)).mul hu
  simpa only [← mul_assoc,← pow_add,Nat.sub_add_cancel h,zero_pow
    (Nat.sub_ne_zero_of_lt (lt_of_le_of_ne h e)),zero_mul,ite_eq_right e] using hh

variable [l.NeBot] {A ι J : Type} [Ring A] [Algebra ℂ A] [Fintype J] {D : ι → A}
  {W : Type} [AddCommGroup W] [Module ℂ W]

theorem limit_words (hr : Tendsto r l (𝓝 0)) (L : κ → A →ₗ[ℂ] ℂ)
    (M : W →ₗ[ℂ] ℂ) (B : List ι → W)
    (hu : ∀ w, Tendsto (fun i ↦ r i ^ w.length * L i (evalList D w)) l (𝓝 (M (B w))))
    (w : J → List ι) (k : J → ℂ) (hw : ∀ j, (w j).length ≤ m)
    (he : (0 : A) = ∑ j, k j • evalList D (w j)) :
    M (∑ j, if (w j).length = m then k j • B (w j) else 0) = 0 := by
  have ht := tendsto_finsetSum Finset.univ fun j _ ↦
    (power_limit hr (hw j) (hu (w j))).const_mul (k j)
  have hz (i : κ) :
      ∑ j, k j * (r i ^ m * L i (evalList D (w j))) = 0 := by
    have h : ∑ j, k j * L i (evalList D (w j)) = 0 := by
      simpa only [map_zero,map_sum,map_smul,smul_eq_mul] using (congrArg (L i) he).symm
    simp_rw [mul_left_comm (k _) (r i ^ m)]
    rw [← mul_sum,h,mul_zero]
  have eq := tendsto_nhds_unique ht (tendsto_const_nhds.congr fun i ↦ (hz i).symm)
  simpa only [map_sum,apply_ite M,map_zero,map_smul,smul_eq_mul,mul_ite,mul_zero] using eq

end BMSZ.Howe.Scale
