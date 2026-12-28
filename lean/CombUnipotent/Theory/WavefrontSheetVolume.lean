import CombUnipotent.Theory.WavefrontSheetPartition

/-! # The descended orbital integral has geometric multiplicity -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {N : Module.End ℂ (middle C P)} {ys : DualPart} {s : Kind}
  {zs : DualPart}

variable {hp : Isotropic C P} {ν : Measure (Vertical C P)}
    {M : Orbital hp.adapted.space ys} {D : Orbital C (induceComplex s (finrank ℂ P) ys)}
variable {hN : RealElement hp.adapted.space N} {hn : HasColumns N ys}
    {ht : RealElement C T} {hc : HasColumns T (induceComplex s (finrank ℂ P) ys)}
variable (hs : RowType C s 0) (hk : 0 < finrank ℂ P)
    (hd : finrank ℂ (middle C P) = ys.sum) (hb : second ys ≤ finrank ℂ P)

include hs hk hd hb

theorem Branches.volume [Fintype (flags hp N T)] [SFinite ν]
    (B : Branches hp ν M D hN hn ht hc)
    {f : Chart V → ℝ} (hf : Probe f) (hu : Function.support f ⊆ B.region) :
    (∫ y, descend hp ν f y ∂M.μ (RealClasses.ofMatrix hN hn)) =
      (Nat.card (flags hp N T) : ℝ) * ∫ x, f x ∂D.μ (RealClasses.ofMatrix ht hc) := by
  let μ := (M.μ (RealClasses.ofMatrix hN hn)).prod ν
  let F := fun i ↦ (piece hp (B.A i) (B.O i)).indicator (f ∘ base hp)
  have h (i) := (B.data i).integral hf
    (fun _ hy ↦ Set.mem_iInter.mp (hu hy).2 i)
  have hi (i) (_ : i ∈ Finset.univ) : Integrable (F i) μ := (h i).1
  have he : (f ∘ base hp) =ᵐ[μ] fun p ↦ ∑ i, F i p := B.partition hs hk hd hb hu
  have hv : Integrable (f ∘ base hp) μ := (integrable_finsetSum _ hi).congr he.symm
  trans ∫ p, (f ∘ base hp) p ∂μ
  · exact (integral_prod _ hv).symm
  rw [integral_congr_ae he,integral_finsetSum _ hi]
  have hx (i) : (∫ p, F i p ∂μ) = ∫ x, f x ∂D.μ (RealClasses.ofMatrix ht hc) := (h i).2
  simp only [hx]
  simp [Nat.card_eq_fintype_card]

end BMSZ.Theory.WavefrontRow.Incidence
