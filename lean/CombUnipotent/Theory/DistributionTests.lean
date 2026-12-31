import CombUnipotent.Theory.DistributionExpansion

/-! # Testing ordinary normalized induction on the Langlands standard basis -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Counting.Continuation Module
open scoped TensorProduct

namespace Langlands
variable {P : WallProduct} {s : Standards P} {e : EvaluationData s}
  {G M : Type} [Group G] [Group M]
  {p : CharacterSpace.Parabolic M G} {b : p.target.Block P.S}

/-- Trace distributions of the virtual Levi classes. It is enough
to compare on evaluated standard families, before imposing any
orbit condition or testing any individual unipotent representation. -/
structure Tests (e : EvaluationData s) (p : CharacterSpace.Parabolic M G)
    (b : p.target.Block P.S) where
  levi : (e.X ⊗[ℂ] (P.R → ℂ)) →ₗ[ℂ] (p.source.test →ₗ[ℂ] ℂ)
  std : ∀ i j, p.transfer (levi (e.ev (s.linear i) ⊗ₜ[ℂ] P.g.ev (s.good j))) =
    b.expand (P.t.irr.repr (P.t.ev (s.target (s.matchAt i j).directLabel)))

namespace Tests
variable (t : Tests e p b)

theorem standard :
    (p.transfer.comp t.levi).comp (TensorProduct.map e.ev P.g.ev) =
      (b.expand.comp (P.t.irr.repr.toLinearMap.comp e.full)).comp
        (TensorProduct.map e.ev P.g.ev) := by
  apply (s.linear.tensorProduct s.good).ext
  rintro ⟨i,j⟩
  simp only [Basis.tensorProduct_apply, LinearMap.comp_apply, TensorProduct.map_tmul,
    LinearEquiv.coe_toLinearMap, t.std, e.full_std]

theorem virtual :
    p.transfer.comp t.levi = b.expand.comp (P.t.irr.repr.toLinearMap.comp e.full) := by
  apply TensorProduct.ext'
  intro x y
  obtain ⟨x,rfl⟩ := e.onto x
  obtain ⟨y,rfl⟩ := P.g.onto y
  have h := LinearMap.congr_fun t.standard (x ⊗ₜ[ℂ] y)
  rwa [LinearMap.comp_apply, LinearMap.comp_apply, TensorProduct.map_tmul] at h

theorem induced (x : e.X) (y : P.R → ℂ) :
    p.transfer (t.levi (x ⊗ₜ[ℂ] y)) =
      b.expand (P.t.irr.repr (P.wall (e.first x ⊗ₜ[ℂ] y))) := by
  rw [← e.tmul]
  exact LinearMap.congr_fun t.virtual _

theorem actual {D : LocalData}
    [hNormalizedTrace : Fact (LocalData.NormalizedTraceOn D)] (hp : p ∈ D.traceModels M G)
    {V : Action M} {Y : Action G} (model : (V,Y) ∈ p.models)
    {x : e.X} {y : P.R → ℂ} (levi : p.source.trace V = t.levi (x ⊗ₜ[ℂ] y)) :
    p.target.trace Y = b.expand (P.t.irr.repr (P.wall (e.first x ⊗ₜ[ℂ] y))) := by
  rw [← CharacterSpace.Parabolic.transfer_trace hp model,levi,t.induced]

end Tests
end Langlands

end BMSZ.Theory
