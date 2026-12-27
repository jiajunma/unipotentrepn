import CombUnipotent.Theory.GoodAbsoluteWeight
import CombUnipotent.Analysis.IntegralTenSingle

/-! # Continuous radial control for the actual input coefficient -/

noncomputable section

namespace BMSZ.Theory.GoodAbsolute
open Analysis
open Analysis.SectionTen.InductionStep
open Analysis.RootDensity Analysis.QuotientDual
open Analysis.Symplectic Analysis.Heisenberg
open Analysis.Positive Analysis.ActualMargins
open MeasureTheory
open scoped Classical

variable {S A : ClassicalGroup} {l : ℕ} {Ω : Oscillator (S.G × A.G) l}
    {E V : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] {μ θ : ℝ} {π : A.G →* (E →L[ℂ] E)} {J : Pairing E V}
    (D : DualPair S.native.defining A.native.defining Ω)
    (hd : A.sig.kind = S.sig.kind.dual) (hπ : ∀ x, Continuous fun g ↦ π g x)
    (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π J)

def radius (A : ClassicalGroup) : A.G → ℝ := mass ∘ A.native.coord

theorem radius_continuous (A : ClassicalGroup) : Continuous (radius A) := by
  unfold radius Function.comp mass
  exact continuous_finsetSum _ fun i _ ↦ ((continuous_apply i).comp A.continuous).abs

omit [IsTopologicalAddGroup V] in
include hb in
theorem control : ∃ (W : Coord A.sig.rank → ℝ) (p : Seminorm ℂ E) (r : Seminorm ℂ V),
    Continuous W ∧ Nonempty (Input A.sig.kind.mult (A.sig.kind.mult ^ 2)
      (A.sig.kind.nu A.sig.dim) μ A.native.profile
      (A.sig.restricted (A.native.haar A.dg).region (A.native.haar A.dg).b) W) ∧
    Continuous p ∧ Continuous r ∧
    CoeffBound (coefficients π J) p r (W ∘ A.native.coord) := by
  obtain ⟨U,p,q,_,hu,hp,hq,hb⟩ := hb.control A.native.hc.pos
  obtain ⟨W,hW,hpos,hle,hw⟩ :=
    ActualExtension.regularize (Data.mult_pos A.sig.kind).le A.native.hc hu
  refine ⟨W,p,q,hW,⟨⟨Data.mult_pos _,A.native.hc,
    A.sig.restrictedDensity (A.native.haar A.dg).subset (A.native.haar A.dg).pos,
    fun t ↦ (hpos t).le,hw⟩⟩,hp,hq,fun g x y ↦ ?_⟩
  exact (hb g x y).trans
    (mul_le_mul_of_nonneg_left (hle _) (mul_nonneg (apply_nonneg _ _) (apply_nonneg _ _)))

end BMSZ.Theory.GoodAbsolute
