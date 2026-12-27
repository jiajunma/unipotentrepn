import CombUnipotent.Cartans.RealMatrixBMarked

/-! # Removing the central sign in type B, both in V and in standard coordinates -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.TypeBModel
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module FormData Change Regular Lines Sum
open CartanB.Langlands
open CartanB (realIncl IntegralWeyl)
attribute [local instance] oddDecidable
variable {t s r n : ℕ} {A B G : Type} [DecidableEq A] [Fintype A]
  {V : Type} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V}
  {H K : Subgroup (V ≃ₗ[ℂ] V)} {pos : Bool}

variable {e : B ⊕ G ≃ Axis t s r A} {o : Axis t s r A ≃ Fin n}

variable {x y : Marked C pos e o} {f : V ≃ₗ[ℂ] V}

theorem neg_sends (C : ClassicalSpace V) (H : Subgroup (V ≃ₗ[ℂ] V)) :
    Sends C (LinearEquiv.neg ℂ) H H := by
  have hm (g : V ≃ₗ[ℂ] V) (x : V) : -(g x) = g (-x) := (map_neg g _).symm
  refine ⟨⟨fun x y ↦ ?_,fun x ↦ map_neg C.J x⟩,fun g hg ↦ ⟨g,hg,hm g⟩,
    fun g hg ↦ ⟨g,hg,hm g⟩⟩
  change C.B (-x) (-y) = _
  simp

theorem neg_det [FiniteDimensional ℂ V] (h : _root_.Odd (finrank ℂ V)) :
    LinearMap.det (LinearEquiv.neg ℂ (M := V)).toLinearMap = -1 := by
  have he : (LinearEquiv.neg ℂ (M := V)).toLinearMap = (-1 : ℂ) • LinearMap.id := by
    apply LinearMap.ext
    intro x
    change -x = (-1 : ℂ) • x
    rw [neg_one_smul]
  rw [he,LinearMap.det_smul,LinearMap.det_id,h.neg_one_pow,mul_one]

theorem adjust (hf : x.relatedBy y f) : x.relatedBy y (f.trans (LinearEquiv.neg ℂ)) := by
  refine ⟨hf.1.trans (neg_sends C _),fun i ↦ ?_,fun ν h k he ↦ hf.2.2 ν h k ?_⟩
  · obtain ⟨c,hc,hg⟩ := hf.2.1 i
    exact ⟨-c,neg_ne_zero.mpr hc,by change -f (x.vector i) = _; rw [hg,neg_smul]⟩
  · intro v
    have hv : -f (h.val v) = k.val (-(f v)) := he v
    rwa [map_neg,neg_inj] at hv

theorem adjust_through (hf : x.relatedBy y f) :
    ∃ g, x.relatedBy y g ∧ LinearMap.det (x.place.through y.place g).toLinearMap = 1 := by
  have hz := through_real x.place y.place hf.1.real
  rcases mul_self_eq_one_iff.mp
      (Analysis.Symplectic.Two.Fock.full_square (C := (odd t s r A pos).space)
        ⟨x.place.through y.place f,hz⟩) with hp|hp
  · exact ⟨_,hf,hp⟩
  · refine ⟨_,adjust hf,?_⟩
    have he : x.place.through y.place (f.trans (LinearEquiv.neg ℂ)) =
        (x.place.through y.place f).trans (LinearEquiv.neg ℂ) := by
      apply LinearEquiv.ext
      intro z
      exact map_neg y.place.P.map _
    change LinearMap.det (x.place.through y.place f).toLinearMap = -1 at hp
    rw [he,trans_det,hp,neg_det (odd_cardinal _ _ _ _),neg_mul_neg,one_mul]

theorem adjust_source [FiniteDimensional ℂ V] (hf : x.relatedBy y f) : x.Related y := by
  rcases hf.1.det_cases with hd|hd
  · exact ⟨_,hf,hd⟩
  · exact ⟨_,adjust hf,by rw [trans_det,hd,neg_det (odd_source x.place),neg_mul_neg,one_mul]⟩

end BMSZ.Counting.RealMatrix.TypeBModel
