import CombUnipotent.Analysis.NativeRallisDecomposition

/-!
# The topology of the maps in JAMS 7.9

Both finite sums are taken with their Fréchet topologies. In (d) we retain the
particular smaller family on the same blocks and exhibit the induced topological
isomorphism from the middle quotient to that family.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open Theory Theory.GoodIntegral Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open Symplectic Symplectic.Two RootDensity ActualMargins
open OscillatorChoice.Rallis Family Family.SiegelFactors OpenCell
open StarExact.IntegralTests Topology
open scoped Classical

attribute [local instance] Two.model_poly QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_smul StarExact.full_t2

section
variable {E V : Type}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]

theorem open_map (x : CW.Frechet E) (y : CW.Frechet V) (f : E →L[ℂ] V)
    (hs : Function.Surjective f) : IsOpenMap f := by
  let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  let : UniformSpace V := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup V := isUniformAddGroup_of_addCommGroup
  obtain ⟨_,_,_,_⟩ := x
  obtain ⟨_,_,_,_⟩ := y
  have : BaireSpace V := frechet_baire _
  exact open_of_surjective f hs

theorem topological (x : CW.Frechet E) (y : CW.Frechet V) (f : E →L[ℂ] V)
    (h : Function.Bijective f) : ∃ e : E ≃L[ℂ] V, e.toContinuousLinearMap = f := by
  let e := LinearEquiv.ofBijective f.toLinearMap h
  have hq := (open_map x y f h.2).isQuotientMap f.continuous h.2
  have he : Continuous e.symm := hq.continuous_iff.mpr (by
    change Continuous (e.symm ∘ e)
    simp only [Function.comp_def,e.symm_apply_apply]
    exact continuous_id)
  exact ⟨⟨e,f.continuous,he⟩,rfl⟩

theorem quotient (x : CW.Frechet E) (y : CW.Frechet V) (f : E →L[ℂ] V)
    (hs : Function.Surjective f) (M : Submodule ℂ E) (h : f.ker = M) :
    ∃ e : (E ⧸ M) ≃L[ℂ] V, ∀ z, e (M.mkQ z) = f z := by
  subst M
  let e := f.toLinearMap.quotKerEquivOfSurjective hs
  have hc : Continuous e := f.ker.isQuotientMap_mkQ.continuous_iff.mpr f.continuous
  have hq := (open_map x y f hs).isQuotientMap f.continuous hs
  have he : Continuous e.symm := hq.continuous_iff.mpr (by
    change Continuous (e.symm ∘ e ∘ f.ker.mkQ)
    simp only [Function.comp_def,e.symm_apply_apply]
    exact f.ker.continuous_mkQ)
  exact ⟨⟨e,hc,he⟩,fun _ ↦ rfl⟩

end

variable (P : SiegelProblem)

theorem direct (h : P.Rallis) (hs : P.s ≠ .Cstar) :
    ∃ e : (∀ k, P.family.space k) ≃L[ℂ] (∀ j, (P.factors.series j).X),
      ∀ g z, e (piAct P.family.action g z) =
        piAct (fun j a ↦ (P.factors.series j).τ a) g (e z) := by
  cases h with
  | direct _ f hf he =>
    obtain ⟨e,hg⟩ := topological (CW.upper_module _).frechet (CW.series_module _).frechet f hf
    subst f
    exact ⟨e,he⟩
  | residual hc => exact (hs hc).elim

variable (Z : P.family.Residue (Lower P.xs))

/-- The closed injection, open projection, and quotient identification use
the same maps. The kernel equality is algebraic, before taking closure. -/
def Strict : Prop :=
  ∃ (f : (∀ k, P.family.space k) →L[ℂ] (SiegelResidual.factor P.factors).X)
    (p : (SiegelResidual.factor P.factors).X →L[ℂ] (∀ j, Z.space j)),
    IsClosedEmbedding f ∧
    (∀ g u, f (piAct P.family.action g u) = (SiegelResidual.factor P.factors).τ g (f u)) ∧
    Function.Surjective p ∧ IsOpenMap p ∧ p.ker = f.range ∧
    (∀ g w, p ((SiegelResidual.factor P.factors).τ g w) = Z.action g (p w)) ∧
    ∃ e : ((SiegelResidual.factor P.factors).X ⧸ f.range) ≃L[ℂ] (∀ j, Z.space j),
      ∀ w, e (f.range.mkQ w) = p w

theorem strict_of_maps
    (f : (∀ k, P.family.space k) →L[ℂ] (SiegelResidual.factor P.factors).X)
    (p : (SiegelResidual.factor P.factors).X →L[ℂ] (∀ j, Z.space j))
    (hi : Function.Injective f)
    (hf : ∀ g u, f (piAct P.family.action g u) = (SiegelResidual.factor P.factors).τ g (f u))
    (hp : Function.Surjective p) (hk : p.ker = f.range)
    (he : ∀ g w, p ((SiegelResidual.factor P.factors).τ g w) = Z.action g (p w)) :
    Strict P Z := by
  have a := (CW.upper_module P.family).frechet
  have b := (CW.factor_module P.factors).frechet
  have c := (CW.lower_module Z).frechet
  have := c.t2
  have hr : IsClosed (Set.range f) := by
    change IsClosed (f.range : Set (SiegelResidual.factor P.factors).X)
    rw [← hk]
    exact p.isClosed_ker
  have cl := CW.Images.Sharp.closed_map f hi a b hr
  exact ⟨f,p,.of_continuous_injective_isClosedMap f.continuous hi cl,hf,hp,
    open_map b c p hp,hk,he,quotient b c p hp _ hk⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
