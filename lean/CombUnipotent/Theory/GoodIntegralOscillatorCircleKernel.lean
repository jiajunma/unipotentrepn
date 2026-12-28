import CombUnipotent.Theory.GoodIntegralOscillatorCircleProject

/-! # The two first modes force the entire closed zero-mean subspace -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open


open ClassicalSpace
open Analysis.SectionTen.Moment
open Complex (I)
open Module SiegelSeed SiegelCircle

namespace Circle

open ClassicalGroup.Family Analysis.OpenCell.Compact Diagonal.Forms
open Family.SiegelFactors
attribute [local instance] dk_left dk_inv locally σfinite inv
  NativePlane.locally_small NativePlane.locally_large

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ}
  {L : Sections R} (B : ScalarSection u ψ L)
  (hs : Setup s xs q) (hc : s = .Cstar) (hk : xs.sum = 2)
  (hψ : u.frame.native.Natural ψ)
  {N : Submodule ℂ L.X} (hN : IsClosed (N : Set L.X))
  (hA : ∀ g x, x ∈ N → L.τ g x ∈ N)

include hs hc hk hψ hN hA

variable (hp : ∀ x, mode B 1 x → x ∈ N) (hm : ∀ x, mode B (-1) x → x ∈ N)

include hp hm

theorem projected (x : L.X) (hx : SiegelCharacter.average B x = 0) (n : ℤ) :
    ∃ y ∈ N, ∀ f : L.X →L[ℂ] ℂ,
      f y = ∫ a, SiegelFourier.character hc hk F a ^ n *
        f (L.τ (R.native.K.subtype a) x) ∂R.dk := by
  let χ := SiegelFourier.character hc hk F
  obtain ⟨y,hy,he⟩ := project B hψ χ (SiegelFourier.continuous hc hk F) x n
  obtain ⟨e,h⟩ := exists_mode B hs hc hk hψ (-n)
  let c := ∫ k, χ k ^ n * B.compact x k ∂R.dk
  have hy' : y = c • e := by
    apply B.inj
    ext a
    rw [he,map_smul,smul_apply,smul_eq_mul,h,mul_comm]
    rfl
  refine ⟨y,?_,hy⟩
  rw [hy']
  by_cases hn : n = 0
  · have hz : c = 0 := by
      simpa only [c,hn,zpow_zero,one_mul] using (SiegelCharacter.average_apply B x).symm.trans hx
    rw [hz,zero_smul]
    exact N.zero_mem
  exact N.smul_mem _ (propagate B hs hc hk hψ hN hA hp hm (neg_ne_zero.mpr hn) h)

theorem kernel : (SiegelCharacter.average B).ker ≤ N := by
  intro x hx
  have := Moment.separating_quotient hN
  apply (Submodule.Quotient.mk_eq_zero _).mp
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro f
  let p := f.comp N.mkQL
  let φ : C(R.native.K,ℂ) := ⟨fun a ↦ p (L.τ (R.native.K.subtype a) x),
    p.continuous.comp ((CW.ModuleOf.scalar B hψ (.inl rfl)).compact x)⟩
  have h : φ = 0 := by
    apply SiegelFourier.unique (SiegelFourier.character hc hk F)
      (SiegelFourier.continuous hc hk F) R.dk (SiegelFourier.unitary hc hk F)
    · intro a b h
      exact congrArg p (SiegelFourier.factors B hs hc hk hψ x h)
    intro n
    obtain ⟨y,hy,he⟩ := projected B hs hc hk hψ hN hA hp hm x hx n
    refine (he p).symm.trans ?_
    have hz : N.mkQL y = 0 := (Submodule.Quotient.mk_eq_zero N).mpr hy
    exact (congrArg f hz).trans (map_zero _)
  have h₀ : p (L.τ (R.native.K.subtype 1) x) = 0 := DFunLike.congr_fun h 1
  rw [map_one,map_one] at h₀
  rw [map_zero]
  exact h₀

end Circle
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
