import CombUnipotent.Theory.OrthogonalCartanNormalizer
import CombUnipotent.Theory.GenuineCartanTransport

/-! # The given orthogonal flag and its real diagonal coordinates -/

noncomputable section

namespace BMSZ.Theory.OrthogonalCartan
open Counting Counting.BlockSigns
open SplitVogan (Torus Character pull)
open GenuineCartan (Plane scale)
open ClassicalSpace (Coord orthogonal)
open FineMatrix.RealO (split split_pad pad split_dot split_star)
open scoped Classical ComplexConjugate

open GoodUnitary (Slots)
open FineMatrix (Frame Model)
open Analysis.SectionTen.InductionStep
open FineMatrix.Native (restricted)
open GenuineCartan (write write_apply block block_apply)
variable {n r : ℕ} {b : DualPart} {V : Type} [AddCommGroup V] [Module ℂ V]
    {E : ClassicalSpace V} {F : Frame E n} {e : Fin n ≃ Slots b}

structure Basis (F : Frame E n) (r : ℕ) where
  u : Space n r ≃ₗ[ℂ] V
  hJ : ∀ x, u ((orthogonal n (n+r)).J x) = E.J (u x)
  hL : ∀ x, u ((orthogonal n (n+r)).L x) = E.L (u x)
  hB : ∀ x y, E.B (u x) (u y) = (orthogonal n (n+r)).B x y
  inl : ∀ x, F.inl x = u (witt n r ((x,0),0))

namespace Basis
variable (B : Basis F r)

def coordinate : E.realGroup ≃* (orthogonal n (n+r)).realGroup := write B.u B.hJ B.hB

theorem det (v : E.realGroup) : LinearMap.det (B.coordinate v).val.toLinearMap =
    LinearMap.det v.val.toLinearMap :=
  LinearMap.det_conj v.val.toLinearMap B.u.symm

theorem restricts {G : Type} [Group G] (D : Model E G) (e : Fin n ≃ Slots b)
    {v : G} {a : Torus n} (hv : B.coordinate (D.act v) = axis n r a) :
    D.Restricts F e v (block e a) := by
  intro x
  have h := write_apply B.u B.hJ B.hB (D.act v) (witt n r ((x,0),0))
  rw [B.inl,B.inl,block_apply,← h]
  rw [coordinate] at hv
  rw [hv]
  apply congrArg B.u
  change diagonal r a _ = _
  rw [diagonal_witt]
  exact congrArg (witt n r) (Prod.ext
    (Prod.ext rfl (show (scale a (x,0)).2 = 0 by ext i; simp [scale])) rfl)

def classified [FiniteDimensional ℂ V]
    (hs : (orthogonal n (n+r)).gradingSignature = E.gradingSignature)
    (hε : (orthogonal n (n+r)).ε = E.ε) (hd : (orthogonal n (n+r)).d = E.d) :
    Basis ((Frame.orthogonalFrame n r).classified hs hε hd) r :=
  let h := Analysis.Symplectic.Classification.classify (orthogonal n (n+r)) E hs hε hd
  ⟨h.choose,h.choose_spec.1,h.choose_spec.2.1,h.choose_spec.2.2,fun x ↦ by
    rw [witt_inl]
    rfl⟩

def native (S : ClassicalGroup) (hs : S.sig.kind = .B ∨ S.sig.kind = .D)
    (hp : S.sig.p = n) (hq : S.sig.q = n+r) :
    Basis (FineMatrix.Native.orthogonal S hs hp hq) r := by
  unfold FineMatrix.Native.orthogonal
  exact classified _ _ _

end Basis

end BMSZ.Theory.OrthogonalCartan
