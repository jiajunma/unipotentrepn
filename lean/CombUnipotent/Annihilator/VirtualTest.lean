import CombUnipotent.Annihilator.Regular
import CombUnipotent.Annihilator.FiniteWeyl

/-! # Testing a Weyl invariant function by finite-dimensional characters -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice} {T : Tensors Q}

theorem OrbitCharacters.test (hv : OrbitCharacters T) (f : Q.Q → ℂ)
    (inv : ∀ w : R.weyl, ∀ δ, f (Q.linear w δ) = f δ)
    (h : ∀ F : T.F, ((T.weights F).map f).sum = 0) (δ : Q.Q) : f δ = 0 := by
  have := R.finite_weyl
  let : Fintype R.weyl := Fintype.ofFinite _
  let s := Finset.univ.image (fun w : R.weyl ↦ Q.linear w δ)
  have hs (β) : β ∈ s ↔ ∃ w : R.weyl, Q.linear w δ = β := by simp [s]
  have hn : s.Nonempty := ⟨_,(hs _).mpr ⟨1,rfl⟩⟩
  obtain ⟨n,F,a,he⟩ := hv δ
  have eq := congrArg ((irrBasis Q.Q).constr ℂ f) (he s hs)
  rw [map_sum,map_sum] at eq
  simp only [map_smul,weightSum_apply,h,smul_zero,Finset.sum_const_zero,Basis.constr_basis] at eq
  have e : ∑ β ∈ s, f β = ∑ _β ∈ s, f δ := by
    refine Finset.sum_congr rfl fun β hβ ↦ ?_
    obtain ⟨w,rfl⟩ := (hs β).mp hβ
    exact inv w δ
  rw [e,Finset.sum_const,nsmul_eq_mul] at eq
  exact (mul_eq_zero.mp eq.symm).resolve_left (by exact_mod_cast hn.card_pos.ne')

end BMSZ.Counting.Continuation.AV
