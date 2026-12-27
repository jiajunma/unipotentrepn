import CombUnipotent.Analysis.SymplecticSpectrum
import CombUnipotent.Analysis.HeisenbergChart

/-! # Phase coordinates on the Heisenberg group -/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open Module Real Weights
open scoped InnerProductSpace

variable {l : ℕ}
open Heisenberg

variable {K : Type*} [TopologicalSpace K]

def join (q p : Coord l) : Phase l := WithLp.toLp 2 fun a ↦ if a.2 then q a.1 else p a.1

def point (x : Phase l) (z : ℝ) : Point l := ⟨fun i ↦ x (i,true),fun i ↦ x (i,false),z⟩

theorem point_join (q p : Coord l) (z : ℝ) : point (join q p) z = ⟨q,p,z⟩ := rfl

theorem point_surj (h : Point l) : ∃ (x : Phase l) (z : ℝ), h = point x z :=
  ⟨join h.q h.p,h.z,rfl⟩

theorem point_turn (x : Phase l) (t : ℝ) :
    point (t • turn l x) 0 =
      rayPoint (-(point x 0).p) (point x 0).q t := rfl

theorem point_scale {x y : Phase l} {w : Coord l}
    (e : ∀ i, y i = exp (pm (w i.1) i.2) * x i) (z : ℝ) :
    point y z = diagonal w (point x z) := by
  apply Point.ext
  · funext i
    change y (i,true) = exp (-(-w) i) * x (i,true)
    rw [e,Pi.neg_apply,neg_neg]
    rfl
  · funext i
    exact e (i,false)
  · rfl

/-- A compact family of implementers covering the unitary group of phase space.
This is a representation-theoretic input about the metaplectic cover. -/
structure Rotations (K : Type*) [TopologicalSpace K] (l : ℕ) where
  rot : K → Implementer l
  continuous : Continuous fun p : Model l × K ↦ (rot p.2).op p.1
  U : K → Phase l ≃ₗᵢ[ℝ] Phase l
  comm : ∀ k x, U k (turn l x) = turn l (U k x)
  onto : ∀ u : Phase l ≃ₗᵢ[ℝ] Phase l, (∀ x, u (turn l x) = turn l (u x)) → ∃ k, U k = u
  acts : ∀ k x z, (rot k).sym (point x z) = point (U k x) z

namespace Rotations

variable (R : Rotations K l)

theorem unitary (k : K) : (R.rot k).UnitaryFrame := by
  intro v
  let x := (R.U k).symm (join v 0)
  have h : R.U k x = join v 0 := by simp [x]
  refine ⟨(point x 0).q,(point x 0).p,fun t ↦ ?_,fun t ↦ ?_⟩
  · change (R.rot k).sym (point (t • x) 0) = _
    rw [R.acts,map_smul,h]
    apply Point.ext <;> simp [point,join,qline] <;> rfl
  · rw [← point_turn,R.acts,map_smul,R.comm,h]
    apply Point.ext <;> simp [point,join,pline,turn] <;> rfl

include R in
theorem split {T : Implementer l} {w : Coord l} (U L : Phase l ≃ₗᵢ[ℝ] Phase l)
    (A : Module.End ℝ (Phase l))
    (hu : ∀ x, U (turn l x) = turn l (U x)) (hl : ∀ x, L (turn l x) = turn l (L x))
    (ht : ∀ x z, T.sym (point x z) = point (L (A x)) z)
    (hw : ∀ x i, U (A x) i = exp (pm (w i.1) i.2) * U x i) :
    ∃ j k : K, ∀ h, (R.rot j).sym (T.sym h) = diagonal w ((R.rot k).sym h) := by
  have hv (x) : L.symm (turn l x) = turn l (L.symm x) := by
    apply L.injective
    rw [L.apply_symm_apply,hl,L.apply_symm_apply]
  obtain ⟨j,hj⟩ := R.onto (L.symm.trans U) fun x ↦ by
    rw [LinearIsometryEquiv.trans_apply,hv,hu,LinearIsometryEquiv.trans_apply]
  obtain ⟨k,hk⟩ := R.onto U hu
  refine ⟨j,k,fun h ↦ ?_⟩
  obtain ⟨x,z,rfl⟩ := point_surj h
  rw [ht,R.acts,R.acts,hj,hk,LinearIsometryEquiv.trans_apply,L.symm_apply_apply]
  exact point_scale (hw x) z

end Rotations
end BMSZ.Analysis.Symplectic
