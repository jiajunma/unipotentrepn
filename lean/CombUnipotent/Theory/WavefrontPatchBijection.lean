import CombUnipotent.Theory.WavefrontPatchDomain

/-! # The product parametrization covers the whole target window once -/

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
  {u : RealClasses hp.adapted.space ys} {v : RealClasses C zs}
  {hN : RealElement hp.adapted.space N} {hn : HasColumns N ys}
  (W : PatchWindow hp N (RealClasses.ofMatrix hN hn) v A c)

theorem PatchWindow.flag_at {p : W.Parameters} (hp' : p ∈ W.rectangle) :
    flagOf P (W.compact.rep p.2.2) ∈ flags hp N (chart.symm (W.point p)) ∧
      flagOf P (W.compact.rep p.2.2) ∈ A := by
  refine ⟨?_,W.region_le (W.compact.flag _ hp'.2.2)⟩
  exact planePoint_fibre hp _ (real_orbit (hp := hp) (W.source.image hp'.2.1)) _

theorem PatchWindow.maps_to : Set.MapsTo W.point W.area (stratum v) :=
  fun _ h ↦ W.detected _ h.2 ⟨_,(W.flag_at h.1).1⟩

theorem PatchWindow.injective : Set.InjOn W.point W.area := by
  intro p hp' q hq he
  have hu := W.unique _ hq.2 (W.maps_to hq)
  have hf := W.flag_at hp'.1
  rw [he] at hf
  have hz := W.compact.injective hp'.1.2.2 hq.1.2.2 (hu.unique hf (W.flag_at hq.1))
  rw [W.point_eq,W.point_eq,hz] at he
  obtain ⟨hy,hr⟩ := planePoint_unique hp _ he
  exact Prod.ext hr (Prod.ext (W.source.injective hp'.1.2.1 hq.1.2.1 hy) hz)

theorem PatchWindow.image_eq : W.point '' W.area = W.target ∩ stratum v := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨p,hp',rfl⟩
    exact ⟨hp'.2,W.maps_to hp'⟩
  rintro x ⟨hx,hv⟩
  obtain ⟨z,hz,hf,y,hy,he⟩ := W.captured x hx hv
  obtain ⟨r,hr⟩ := (planePoint_resolve hp hN hn _ hf).2
  have hh : W.point (r,y,z) = x := by
    change planePoint hp (W.compact.rep z) (W.source.coord y) r = _
    rwa [he]
  exact ⟨(r,y,z),⟨⟨trivial,hy,hz⟩,show W.point (r,y,z) ∈ W.target by rwa [hh]⟩,hh⟩

end BMSZ.Theory.WavefrontRow.Incidence.Germs
