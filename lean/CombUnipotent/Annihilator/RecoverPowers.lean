import CombUnipotent.Annihilator.CentralDirections

/-! # From a condition on the regular dominant cone to all pure powers -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module
open scoped Classical

theorem remove_fixed {E : Type} (F : Module.End ℂ (E → ℂ)) (b t : E → ℂ) (m : ℕ)
    (fixed : ∀ i (p : E → ℂ), F (p*t^i) = F p * t^i)
    (lower : ∀ k < m, F (b^k) = 0) : F ((b+t)^m) = F (b^m) := by
  rw [add_pow,map_sum,Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr (by omega))]
  · simp
  intro i hi he
  have hi' : i < m := by have := Finset.mem_range.mp hi; omega
  rw [← nsmul_eq_mul',map_nsmul,fixed,lower i hi',zero_mul,smul_zero]

namespace Flag.Roots.Lattice

variable {D : LieData} {B : Flag D} {R : B.Roots} (Q : R.Lattice) (lam : B.Weight)
    (F : Module.End ℂ (B.h → ℂ))

/-- Degree m is only required to lie in V. At smaller degrees the
hypothesis is zero. This also gives the vanishing result by taking V = 0. -/
theorem recover (hg : RootGeometry R) (m : ℕ) (V : Submodule ℂ (B.h → ℂ))
    (fixed : ∀ δ : B.Weight, (∀ w : R.weyl, w.val δ = δ) →
      ∀ i (p : B.h → ℂ), F (p*(⇑δ)^i) = F p * (⇑δ)^i)
    (lo : ∀ k < m, ∀ q : Q.Q, R.RegularWeight (lam+q.val) →
      R.DominantWeight (lam+q.val) → F ((⇑(lam+q.val))^k) = 0)
    (hi : ∀ q : Q.Q, R.RegularWeight (lam+q.val) → R.DominantWeight (lam+q.val) →
      F ((⇑(lam+q.val))^m) ∈ V) :
    Powers.space ⊤ m ≤ V.comap F := by
  apply Submodule.span_le.mpr
  rintro _ ⟨ν,_,rfl⟩
  obtain ⟨β,hβ,δ,hδ,rfl⟩ := Q.split_weight hg ν
  have van (k : ℕ) (hk : k < m) : Q.samples lam k ≤ F.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨q,hr,hd,rfl⟩
    exact LinearMap.mem_ker.mpr (lo k hk q hr hd)
  have incl : Q.samples lam m ≤ V.comap F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨q,hr,hd,rfl⟩
    exact hi q hr hd
  change F ((⇑β + ⇑δ : B.h → ℂ)^m) ∈ V
  rw [remove_fixed F _ _ m (fixed δ hδ) (fun k hk ↦
    LinearMap.mem_ker.mp (van k hk (Q.powers lam hg k (Powers.pure hβ _))))]
  exact incl (Q.powers lam hg m (Powers.pure hβ _))

end Flag.Roots.Lattice
end BMSZ.Counting.Continuation.AV
