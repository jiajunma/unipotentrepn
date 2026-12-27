import CombUnipotent.Analysis.SharpEmbedding
import CombUnipotent.Analysis.SharpReversePhase
import CombUnipotent.Analysis.SharpCover

/-! # The large group estimate and its restriction to the first factor -/

noncomputable section
namespace BMSZ.Analysis.Sharp
open RootDensity Polar MeasureTheory
open Real (exp exp_pos exp_add exp_le_exp)
open scoped Classical

open SectionTen.InductionStep Symplectic Heisenberg Two QuotientDual
open Heisenberg.TensorIdentification ActualMargins
variable {S A U R : ClassicalGroup} {l m n : ℕ} (d : ClassicalGroup.Diagram S A U R l m n)

include d in
theorem reverse_mult : R.sig.kind.mult = S.sig.kind.mult := by
  rw [d.signature.mult,d.src,Kind.dual_mult]

include d in
theorem reverse_gap :
    first R.sig S.sig (unitOrder S.sig) = second S.sig A.sig U.sig := by
  rw [first,unitOrder,d.signature.dim,Nat.cast_add,second]
  ring

include d in
theorem reverse_shift :
    corrected R.sig S.sig (unitOrder S.sig) =
    reverseOrder S.sig A.sig U.sig - U.sig.dim := by
  rw [corrected,reverse_gap d,d.signature.nu,Kind.delta,reverse_mult d,reverseOrder,Kind.delta]
  ring

theorem Upper.restrict {η : ℝ} {F : R.G → ℂ} (h : Upper R η F) :
    Upper A (η+U.sig.dim) (fun x ↦ F (d.j x)) := by
  obtain ⟨K,k,hk,hF⟩ := h
  refine ⟨K,k,hk,fun x ↦ (hF _).trans_eq ?_⟩
  rw [reference,reference,coord_embed d,poly,poly,ActualExtension.mass_embed,
    growth,growth,rho,rho,ActualExtension.mass_embed,ActualExtension.moment_embed,
    d.signature.nu,Kind.alpha,Kind.alpha,d.signature.mult,d.signature.beta]
  ring_nf

theorem tensor_of_middle (p : d.Phases) (he : 0 < second S.sig A.sig U.sig) :
    ∃ X : Product l m ≃L[ℂ] Model n, Splits X d.ambient d.first d.second d.j d.ι := by
  let μ := A.sig.kind.nu A.sig.dim - S.sig.dim + S.sig.kind.delta + 1
  have hδ : 0 < S.sig.kind.delta := by
    have h := S.sig.kind.alpha_pos
    unfold Kind.alpha at h
    unfold Kind.delta
    linarith
  apply (d.normalization p).tensor (μ := μ)
  exact ⟨d.src,d.tgt,by unfold first μ; linarith,he,by unfold first μ; linarith⟩

theorem reverse_phase (p : d.Phases) (hv : R.sig.p = R.sig.q ∨ ¬ unitaryGrade S.sig.kind) :
    ReverseAligned d.first d.second :=
  reverse_aligned d.D d.D' p.middle p.source p.target (d.normalization p).first
    (d.normalization p).last (matches_ambient d.signature d.src d.tgt hv)

end BMSZ.Analysis.Sharp
