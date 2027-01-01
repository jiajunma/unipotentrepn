import CombUnipotent.CountingProof.HeckeProduct

noncomputable section

namespace BMSZ.Counting.Hecke

open OAI.KLInvariance

universe u v
variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable (cs : CoxeterSystem M W)

/-- The identity and the simple left operators generate every vector. -/
theorem regular_induction (P : Regular W → Prop)
    (hzero : P 0) (hone : P (standard 1))
    (hadd : ∀ f g, P f → P g → P (f + g))
    (hsmul : ∀ (c : Scalars) f, P f → P (c • f))
    (hleft : ∀ (i : B) f, P f → P (actLeft cs i f)) (v : Regular W) : P v := by
  have hword : ∀ ω : List B,
      P (OAI.KLInvariance.Hecke.leftWord cs parameter ω (standard 1)) := by
    intro ω
    induction ω with
    | nil =>
        simpa only [OAI.KLInvariance.Hecke.leftWord_nil, one_apply_eq_self] using hone
    | cons i ω ih =>
        rw [OAI.KLInvariance.Hecke.leftWord_cons]
        change P (actLeft cs i
          (OAI.KLInvariance.Hecke.leftWord cs parameter ω (standard 1)))
        exact hleft i _ ih
  have hstandard : ∀ w : W, P (standard w) := by
    intro w
    obtain ⟨l, hl, hw⟩ := cs.exists_isReduced w
    have h := hword l
    simp only [standard] at h ⊢
    rw [OAI.KLInvariance.Hecke.leftWord_one cs parameter hl] at h
    rw [hw]
    exact h
  induction v using Finsupp.induction_linear with
  | zero => exact hzero
  | add x y hx hy => exact hadd x y hx hy
  | single w c =>
      have hs : P (c • standard w) := hsmul c (standard w) (hstandard w)
      simpa [standard, OAI.KLInvariance.Hecke.basis, Finsupp.smul_single] using hs

end BMSZ.Counting.Hecke
