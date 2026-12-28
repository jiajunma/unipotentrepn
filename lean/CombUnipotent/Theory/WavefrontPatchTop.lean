import CombUnipotent.Theory.WavefrontPatchBijection

/-! # The top tangent isomorphism at every point of the patch -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {zs ys : DualPart} {s : Kind} {N : Module.End ℂ (middle C P)}

attribute [local instance] compactTopology compactTopologicalGroup compactSpace compactT2
  compactCountable compactMeasurable compactBorel flagTopology

variable {hp : Isotropic C P} {A : Set (Submodule ℂ V)} {c : ℝ≥0}
  {u : RealClasses hp.adapted.space ys} {v : RealClasses C (induceComplex s (finrank ℂ P) ys)}
  {hN : RealElement hp.adapted.space N} {hn : HasColumns N ys}
  (W : PatchWindow hp N (RealClasses.ofMatrix hN hn) v A c)

theorem PatchWindow.regular (hs : RowType C s 0) (hk : 0 < finrank ℂ P)
    (hd : finrank ℂ (middle C P) = ys.sum) (hb : second ys ≤ finrank ℂ P)
    {p : W.Parameters} (h : p ∈ W.area) :
    TangentRegular hp (chart.symm (W.source.coord p.2.1))
      (chart.symm (slicePoint hp W.source.coord p)) := by
  have hr := W.source.image h.1.2.1
  obtain ⟨hn',hc',_⟩ := hr
  have ht := W.maps_to h
  obtain ⟨_,hc,_⟩ := ht
  rw [show W.point p = sectionPoint hp W.compact.rep W.source.coord p from rfl,
    section_operator] at hc
  let k := W.compact.rep p.2.2
  have h' : Preserves C C k.val := ⟨rfl,rfl,k.prop.1.1,k.prop.1.2⟩
  have he : RealOrbit C (chart.symm (slicePoint hp W.source.coord p))
      (k.val.conj (chart.symm (slicePoint hp W.source.coord p))) :=
    ⟨_,Conjugate.of_preserves h' _⟩
  exact tangent_regular hs hk hd hb hn' hc' (slice_translate hp _ _) fun i ↦
    (he.ranks i).trans (hc i)

end BMSZ.Theory.WavefrontRow.Incidence.Germs
