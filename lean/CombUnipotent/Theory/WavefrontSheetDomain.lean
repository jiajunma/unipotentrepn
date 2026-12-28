import CombUnipotent.Theory.WavefrontSheetBound

/-! # Real compact and nilradical variables in the descent of orbital tests -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {N : Module.End ℂ (middle C P)} {ys : DualPart} {s : Kind}
  {zs : DualPart}

/-- The two integration variables after fixing a point on the Levi orbit. -/
structure Vertical (C : ClassicalSpace V) (P : Submodule ℂ V) where
  k : C.compactGroup
  R : Module.End ℂ V
  strict : R ∈ Levi.strict C P
  real : C.IsReal R

instance : MeasurableSpace (Vertical C P) :=
  MeasurableSpace.comap (fun v : Vertical C P ↦
    (chart v.k.val.toLinearMap, chart v.R)) inferInstance

abbrev Domain (C : ClassicalSpace V) (P : Submodule ℂ V) :=
  Chart (middle C P) × Vertical C P

variable (hp : Isotropic C P)

def base (p : Domain C P) : Chart V :=
  chart (p.2.k.val.conj (hp.diagonal 0 (chart.symm p.1) + p.2.R))

def mark (p : Domain C P) : Submodule ℂ V :=
  P.map p.2.k.val.toLinearMap

theorem in_fibre (p : Domain C P) (h : RealOrbit hp.adapted.space N (chart.symm p.1)) :
    mark p ∈ flags hp N (chart.symm (base hp p)) := by
  let A := hp.diagonal 0 (chart.symm p.1) + p.2.R
  have hg : Preserves C C p.2.k.val :=
    ⟨rfl,rfl,p.2.k.prop.1.1,p.2.k.prop.1.2⟩
  rw [base,LinearEquiv.symm_apply_apply]
  exact ⟨A,⟨_,h,_,p.2.strict,p.2.real,rfl⟩,_,Conjugate.of_preserves hg A,rfl⟩

end BMSZ.Theory.WavefrontRow.Incidence
