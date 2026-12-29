import CombUnipotent.Analysis.NativeAdmissible
import CombUnipotent.Analysis.NativeSmooth
import CombUnipotent.Analysis.NativeTransfer
import CombUnipotent.Analysis.NativeFullRank

/-! # Admissibility for every full theta lift of a Casselman–Wallach source -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup

open MeasureTheory QuotientDual StarExact.Decay BMSZ.Analysis.SectionTen.Moment
open Fock Fock.Analytic Heisenberg Symplectic

attribute [local instance] dk_compact dk_count dk_finite dk_open dk_inv dk_right

variable {S A : ClassicalGroup} {E : Type} [AddCommGroup E] [Module ℂ E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] {π : A.G →* (E →L[ℂ] E)}

theorem SmoothModerate.compact_accepts (a : SmoothModerate A π) :
    Accepts A.dk (fun k ↦ (A.native.K.subtype k)⁻¹) π {κ | Continuous κ} := by
  have := a.poly
  have := a.count
  let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  have := a.complete
  exact accepts_compact (fun x ↦ (a.strong x).comp continuous_subtypeVal.inv)

theorem SmoothModerate.compact_dense (a : SmoothModerate A π) :
    Dense (finiteSpace A.native.K.subtype π : Set E) := by
  have := a.poly
  have := a.separated
  exact finite_dense (fun x ↦ (a.strong x).comp continuous_subtypeVal.inv) a.compact_accepts

namespace SchrödingerPair

variable (P : SchrödingerPair S A)

/-- No convergence witness, dimension inequality or irreducibility assumption
is used. The action is on the full Hausdorff quotient. -/
theorem full_admissible (a : CasselmanWallach P.source π) :
    Admissible S.dk S.native.K.subtype (full P.ω π) := by
  have := a.poly
  have := a.count
  have h := P.full_smooth π
  have : T2Space (Lift P.ω π) := h.separated
  have : FirstCountableTopology (Lift P.ω π) := h.count
  have : BaireSpace (Lift P.ω π) := baire_of_complete h.complete
  obtain ⟨ι, hi, α, β, R, φ, C, ho, hφi, hφd, h1, hφ⟩ := P.polynomial_model
  obtain ⟨D, _⟩ := a.length
  refine full_rank P.ω π (fun y ↦ (h.strong y).comp continuous_subtypeVal) h.compact_accepts
    hφd D.act (P.target_types C ho hφi h1 hφ) (P.transfer_source C ho hφ D) ?_
  intro p
  have hf := (P.polynomial_orbits (LinearMap.ker_eq_bot.mpr C.injective) ho hφi h1 hφ p).1.1
  have hc : Continuous fun k : A.native.K ↦ rightAction P.ω k.val (φ p) :=
    (P.ω.strong (φ p)).comp (continuous_const.prodMk continuous_subtypeVal)
  exact rank_of_reproduced P.ω π a.admissible
    (finite_reproduced A.dk A.native.K.subtype (rightAction P.ω) (φ p) hc hf)

end SchrödingerPair
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
