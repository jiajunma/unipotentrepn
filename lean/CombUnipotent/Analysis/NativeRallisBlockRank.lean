import CombUnipotent.Analysis.NativeRallisInductionNative

/-! # The residual rank in the general doubling configuration -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Block
open Theory RootDensity
open scoped Classical

variable {A U R : ClassicalGroup} {κ : ℕ}

/-- Signature data for (7.9). The size of a theta lift plays no role. -/
structure FlagRank (a b : Signature) (κ : ℕ) : Prop where
  kind : a.kind = b.kind
  left : b.p = a.p + κ
  right : b.q = a.q + κ
  even : a.kind = .Cstar ∨ a.kind = .Dstar → κ % 2 = 0

theorem FlagRank.target {a b : Signature} (e : FlagRank a b κ) :
    b.dim = a.dim + 2 * κ := by rw [Signature.dim,Signature.dim,e.left,e.right]; omega

theorem flagRank_of (b : System A U R) (hr : SiegelSeed.Split R.space)
    (hp : A.sig.p ≤ U.sig.p) (hq : A.sig.q ≤ U.sig.q) :
    FlagRank A.sig U.sig (U.sig.p - A.sig.p) := by
  obtain ⟨he,hk⟩ := (SiegelSeed.split_iff_grades R.native.matched).mp hr
  have hl := b.signature.left
  have hm := b.signature.right
  have ha := A.sig.valid
  have hu := U.sig.valid
  refine ⟨?_,by omega,by omega,?_⟩
  · rcases b.signature.kinds with ⟨_,h,h'⟩ | ⟨e,f⟩
    · rcases h with h|h <;> rcases h' with h'|h' <;>
        simp [Valid,h,h'] at ha hu ⊢ <;> omega
    exact e.symm.trans f
  · intro h
    have h' : R.sig.kind = A.sig.kind := by
      rcases b.signature.kinds with ⟨_,a,_⟩|⟨e,_⟩
      · unfold ActualExtension.orth at a
        rcases h with h|h <;> simp [h] at a
      exact e
    rcases h with h|h <;>
      simp [Valid,h',h,Orbit.quaternionic] at ha hk <;> omega

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Block
