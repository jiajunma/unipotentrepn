import CombUnipotent.Orbit.AffineZariski
import CombUnipotent.Orbit.Rank
import Mathlib.LinearAlgebra.Determinant

/-! # Polynomial certificates for lower bounds on ranks of powers -/

noncomputable section

namespace BMSZ.Orbit.Zariski
open Module LinearMap

variable {E V W : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

theorem sum {ι : Type*} (s : Finset ι) (f : ι → E → ℂ) (h : ∀ i ∈ s, f i ∈ functions E) :
    (fun x ↦ ∑ i ∈ s, f i x) ∈ functions E := by
  rw [show (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, f i from funext fun x ↦
    (Finset.sum_apply x s f).symm]
  exact (functions E).sum_mem h

theorem prod {ι : Type*} (s : Finset ι) (f : ι → E → ℂ) (h : ∀ i ∈ s, f i ∈ functions E) :
    (fun x ↦ ∏ i ∈ s, f i x) ∈ functions E := by
  rw [show (fun x ↦ ∏ i ∈ s, f i x) = ∏ i ∈ s, f i from funext fun x ↦
    (Finset.prod_apply x s f).symm]
  exact (functions E).prod_mem h

theorem power_entry (n : ℕ) (v : V) (l : Dual ℂ V) :
    (fun T : Module.End ℂ V ↦ l ((T^n) v)) ∈ functions (Module.End ℂ V) := by
  induction n generalizing l with
  | zero => simpa using constant (E := Module.End ℂ V) (l v)
  | succ n ih =>
    let b := Module.finBasis ℂ V
    let t (i) (T : Module.End ℂ V) := (b.coord i) ((T^n) v) * l (T (b i))
    have he (T : Module.End ℂ V) : l ((T^(n+1)) v) = ∑ i, t i T := by
      rw [pow_succ',Module.End.mul_eq_comp,comp_apply]
      conv_lhs => rw [← b.sum_repr ((T^n) v)]
      simp only [map_sum,map_smul,smul_eq_mul,t,Basis.coord_apply]
    rw [funext he]
    apply sum
    intro i _
    exact (functions _).mul_mem (ih (b.coord i)) (linear (l.comp (LinearMap.applyₗ (b i))))

theorem det_regular (F : E → Module.End ℂ W)
    (h : ∀ w (l : Dual ℂ W), (fun x ↦ l (F x w)) ∈ functions E) :
    (fun x ↦ LinearMap.det (F x)) ∈ functions E := by
  let b := Module.finBasis ℂ W
  simp only [← det_toMatrix b,Matrix.det_apply',toMatrix_apply]
  apply sum
  intro σ _
  refine (functions E).mul_mem (constant _) ?_
  apply prod
  intro i _
  exact h (b i) (b.coord (σ i))

theorem power_det (n : ℕ) (p : V →ₗ[ℂ] W) (s : W →ₗ[ℂ] V) :
    (fun T : Module.End ℂ V ↦ LinearMap.det (p ∘ₗ (T^n) ∘ₗ s)) ∈ functions (Module.End ℂ V) :=
  det_regular _ fun w l ↦ power_entry n (s w) (l.comp p)

theorem lower (T : Module.End ℂ V) (n : ℕ) :
    ∃ f ∈ functions (Module.End ℂ V), f T = 1 ∧
      ∀ S, f S ≠ 0 → powerRank T n ≤ powerRank S n := by
  let U := range (T^n)
  obtain ⟨p,hp⟩ := U.subtype.exists_leftInverse_of_injective
    (ker_eq_bot.mpr U.subtype_injective)
  obtain ⟨s,hs⟩ := (T^n).rangeRestrict.exists_rightInverse_of_surjective
    (range_eq_top.mpr (fun y ↦ by obtain ⟨x,hx⟩ := y.prop; exact ⟨x,Subtype.ext hx⟩))
  refine ⟨_,power_det n p s,?_,fun S h ↦ ?_⟩
  · have he : (T^n) ∘ₗ s = U.subtype := by
      change (U.subtype ∘ₗ (T^n).rangeRestrict) ∘ₗ s = _
      rw [comp_assoc,hs,comp_id]
    rw [he,hp,det_id]
  · have hi : Function.Injective ((S^n) ∘ₗ s) := by
      intro x y he
      exact (LinearMap.equivOfDetNeZero _ h).injective (congrArg p he)
    change finrank ℂ U ≤ _
    rw [← finrank_range_of_inj hi]
    exact Submodule.finrank_mono (range_comp_le_range _ _)

theorem certificate {T S : Module.End ℂ V} (hn : IsNilpotent T)
    (hs : ∀ n, powerRank T n ≤ powerRank S n) :
    ∃ f ∈ functions (Module.End ℂ V), f S = 1 ∧
      ∀ U, f U ≠ 0 → ∀ n, powerRank T n ≤ powerRank U n := by
  obtain ⟨l,hl⟩ := hn
  choose f hf he ht using lower S
  refine ⟨_,prod (Finset.range l) f (fun i _ ↦ hf i),by simp [he],fun U h n ↦ ?_⟩
  by_cases hk : n < l
  · exact (hs n).trans (ht n U (fun h₀ ↦ h (Finset.prod_eq_zero (Finset.mem_range.mpr hk) h₀)))
  rw [powerRank,pow_eq_zero_of_le (le_of_not_gt hk) hl,range_zero,finrank_bot]
  exact Nat.zero_le _

theorem ranks_open {T : Module.End ℂ V} (hn : IsNilpotent T) :
    (topology (Module.End ℂ V)).IsOpen {S | ∀ n, powerRank T n ≤ powerRank S n} := by
  intro S hs
  obtain ⟨f,hf,he,h⟩ := certificate (S := S) hn hs
  exact ⟨f,hf,he.symm ▸ one_ne_zero,h⟩

end BMSZ.Orbit.Zariski
