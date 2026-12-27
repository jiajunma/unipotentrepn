import CombUnipotent.Theory.GenuineCartanTransport

/-! # The very same Witt coordinates as the chosen maximal isotropic flag -/

noncomputable section

namespace BMSZ.Theory.GenuineCartan
open Counting Counting.BlockSigns
open SplitVogan (Torus Character pull)
open scoped Classical

open GoodUnitary (Slots)
open FineMatrix (Frame Model)
open ClassicalSpace (Coord symplectic)
open Analysis.SectionTen.InductionStep
open FineMatrix.Native (full character)
variable {n : ℕ} {b : DualPart} {V : Type} [AddCommGroup V] [Module ℂ V]
    {E : ClassicalSpace V} {F : Frame E n} {e : Fin n ≃ Slots b}

structure Basis (F : Frame E n) where
  u : Plane n ≃ₗ[ℂ] V
  hJ : ∀ x, u ((symplectic n).J x) = E.J (u x)
  hL : ∀ x, u ((symplectic n).L x) = E.L (u x)
  hB : ∀ x y, E.B (u x) (u y) = (symplectic n).B x y
  inl : ∀ x, F.inl x = u (x,0)

namespace Basis
variable (B : Basis F)

def coordinate : E.realGroup ≃* (symplectic n).realGroup := write B.u B.hJ B.hB

theorem restricts {G : Type} [Group G] (D : Model E G) (e : Fin n ≃ Slots b)
    {v : G} {a : Torus n} (hv : B.coordinate (D.act v) = axis n a) :
    D.Restricts F e v (block e a) := by
  intro x
  have h := write_apply B.u B.hJ B.hB (D.act v) (x,0)
  rw [B.inl,B.inl,block_apply,← h]
  rw [coordinate] at hv
  rw [hv]
  apply congrArg B.u
  exact Prod.ext rfl (show (scale a (x,0)).2 = 0 by ext i; simp [scale])

def classified [FiniteDimensional ℂ V] (hs : (symplectic n).gradingSignature = E.gradingSignature)
    (hε : (symplectic n).ε = E.ε) (hd : (symplectic n).d = E.d) :
    Basis ((Frame.symplecticFrame n).classified hs hε hd) :=
  let h := Analysis.Symplectic.Classification.classify (symplectic n) E hs hε hd
  ⟨h.choose,h.choose_spec.1,h.choose_spec.2.1,h.choose_spec.2.2,fun _ ↦ rfl⟩

def native (S : ClassicalGroup) (hm : S.sig.kind = .M) (hp : S.sig.p = n) (hq : S.sig.q = n) :
    Basis (FineMatrix.Native.symplectic S (.inl hm) hp hq) := by
  unfold FineMatrix.Native.symplectic
  exact classified _ _ _

end Basis

end BMSZ.Theory.GenuineCartan
