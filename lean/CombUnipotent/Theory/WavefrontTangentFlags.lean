import CombUnipotent.Theory.WavefrontBranchMeasurable
import CombUnipotent.Theory.WavefrontSheetStable

/-! # Fixed inducing flags and lines in the nilradical -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

attribute [local instance] groupTopology groupTopologicalGroup group_sigmaCompact flagTopology

variable (hp : Isotropic C P)

theorem flag_self (hx : X ∈ hp.realInductionSet N) : P ∈ flags hp N X := by
  refine ⟨X,hx,LinearEquiv.refl ℂ V,⟨Preserves.refl C,fun _ ↦ rfl⟩,?_⟩
  ext v
  rw [Submodule.mem_map_equiv]
  rfl

theorem translate_add (hx : X ∈ hp.realInductionSet N) (r : realRadical C P) :
    X + chart.symm r.val ∈ hp.realInductionSet N := by
  obtain ⟨Y,hy,R,hR,h,rfl⟩ := hx
  refine ⟨Y,hy,R + chart.symm r.val,(Levi.strict C P).add_mem hR r.prop.1,
    fun v ↦ ?_,add_assoc _ _ _⟩
  simp only [LinearMap.add_apply,map_add,h v,r.prop.2 v]

theorem line_flag (hx : X ∈ hp.realInductionSet N) (r : realRadical C P) (t : ℝ) :
    P ∈ flags hp N (chart.symm (chart X + t • r.val)) := by
  rw [map_add,LinearEquiv.symm_apply_apply]
  exact flag_self hp (translate_add hp hx (t • r))

theorem flags_small {Y : Chart V} {g : C.realGroup} {A : Set (Submodule ℂ V)}
    (hx : X ∈ hp.realInductionSet N) (hy : P ∈ flags hp N (chart.symm Y))
    (hh : ∃! Q, Q ∈ flags hp N (chart.symm Y) ∧ Q ∈ A)
    (hpA : P ∈ A) (hgA : P.map g.val.toLinearMap ∈ A) (hg : groupConj g (chart X) = Y) :
    P.map g.val.toLinearMap = P := by
  have h : P.map g.val.toLinearMap ∈ flags hp N (chart.symm Y) := by
    rw [← hg,flags_conj,LinearEquiv.symm_apply_apply]
    exact ⟨P,flag_self hp hx,rfl⟩
  exact hh.unique ⟨h,hgA⟩ ⟨hy,hpA⟩

end BMSZ.Theory.WavefrontRow.Incidence.Germs
