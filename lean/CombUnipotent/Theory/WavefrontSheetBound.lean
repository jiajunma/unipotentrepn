import CombUnipotent.Theory.WavefrontSheetLeading

/-! # The whole real slice lies in the power rank bound -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {N : Module.End ℂ (middle C P)} {ys : DualPart} {s : Kind}
  {zs : DualPart}

variable (hp : Isotropic C P)

theorem slice_bound (hs : RowType C s 0) (hk : 0 < finrank ℂ P)
    (hb : second ys ≤ finrank ℂ P) (hN : RealElement hp.adapted.space N)
    (hc : HasColumns N ys) (hy : Y ∈ hp.realInductionSet N) :
    Below Y (induceComplex s (finrank ℂ P) ys) := by
  obtain ⟨X,rfl⟩ := hp.coordinates.conj.surjective Y
  have he := Conjugate.of_preserves (C.rebase_preserves hp.coordinates) X
  let M := {N' | RealOrbit hp.adapted.space N N'}
  have hm : ∀ N' ∈ M, RealOrbit hp.adapted.space N N' := fun _ h ↦ h
  have hM : ∀ N' ∈ M, RealElement hp.adapted.space N' :=
    fun _ h ↦ (Parabolic.same_source h hN hc.kill).choose
  have hx := (hp.coordinate_family hM X).mpr hy
  intro i
  rw [← Jordan.ranks_of_similar he.act i]
  exact hp.wittData.family_bound (hp.adapted.row hs) hN hc.kill hm hc hk
    (by rwa [dim_radical_ker hN.skew hc]) hx i

end BMSZ.Theory.WavefrontRow.Incidence
