import CombUnipotent.Cartans.RealMatrixPositionMove

/-! # The unsplit Cartans in both parities and in dimension zero -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Regular
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module Module.End FormData Change
variable {V : Type} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {H K N : Subgroup (V ≃ₗ[ℂ] V)} {f g : V ≃ₗ[ℂ] V}

variable [FiniteDimensional ℂ V]

theorem negating (C : ClassicalSpace V) (H : Subgroup (V ≃ₗ[ℂ] V))
    (hp : _root_.Odd (finrank ℂ V)) : Reversing C H := by
  let m : V ≃ₗ[ℂ] V := LinearEquiv.neg ℂ
  have hm (g : V ≃ₗ[ℂ] V) (x : V) : m (g x) = g (m x) := (map_neg g _).symm
  refine ⟨m,⟨?_,fun g hg ↦ ⟨g,hg,hm g⟩,fun g hg ↦ ⟨g,hg,hm g⟩⟩,?_⟩
  · refine ⟨fun x y ↦ ?_,fun x ↦ map_neg C.J x⟩
    change C.B (-x) (-y) = _
    simp
  · have he : m.toLinearMap = (-1 : ℂ) • LinearMap.id := by
      apply LinearMap.ext
      intro x
      change -x = (-1 : ℂ) • x
      rw [neg_one_smul]
    rw [he,LinearMap.det_smul,LinearMap.det_id,hp.neg_one_pow,mul_one]

theorem zero_special (h : Orth C H K) (hd : finrank ℂ V = 0) : Special C H K := by
  have ht := finrank_zero_iff.mp hd
  obtain ⟨f,hf⟩ := h
  have he : f.toLinearMap = LinearMap.id := LinearMap.ext fun _ ↦ Subsingleton.elim _ _
  exact ⟨_,hf,by rw [he,LinearMap.det_id]⟩

variable {p q : ℕ}

theorem TypeB.special {x y : CartanB.Cartan p q} (h : TypeB H C x) (k : TypeB K C y)
    (hs : C.gradingSignature = (p,q)) (hp : _root_.Odd (p+q)) :
    Special C H K ↔ x = y := by
  have hn : _root_.Odd (finrank ℂ V) := by rw [← C.gradingSignature_sum,hs]; exact hp
  exact ⟨fun z ↦ (h.orth k).mp z.orth,fun he ↦ ((h.orth k).mpr he).special (negating C H hn)⟩

theorem TypeD.single {x y : CartanD.Shape p q} (h : TypeD H C x) (k : TypeD K C y)
    (hs : C.gradingSignature = (p,q)) (hu : 0 < x.s + x.r + x.split ∨ p+q = 0) :
    Special C H K ↔ x = y := by
  refine ⟨fun z ↦ (h.orth k).mp z.orth,fun he ↦ ?_⟩
  have ho := (h.orth k).mpr he
  rcases hu with hu|hu
  · exact ho.special (h.reversing.mpr hu)
  · exact zero_special ho (by rw [← C.gradingSignature_sum,hs]; exact hu)

end BMSZ.Counting.RealMatrix.Regular
