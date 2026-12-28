import CombUnipotent.Theory.WavefrontGermFourier

/-! # Descending Fourier tests to the zero linear block -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}
  {N : Module.End ℂ (middle C P)} {ys : DualPart} {s : Kind}
  {zs : DualPart} {L G : Type} [Group L] [Group G]

theorem leading_congr (D : Orbital C zs) (n : OrbitCycle C zs)
    {f g : Chart V → ℝ} (h : ∀ x, RealElement C (chart.symm x) → f x = g x) :
    leading D n f = leading D n g := by
  unfold leading
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  congr 1
  apply integral_congr_ae
  filter_upwards [D.concentrated z] with x hx
  exact h x hx.choose

theorem zero_block (hp : Isotropic C P) {y : Chart (middle C P)}
    (hy : RealElement hp.adapted.space (chart.symm y)) :
    Block hp (middlePoint hp y) := by
  rw [Block,middlePoint,LinearEquiv.symm_apply_apply]
  exact ⟨hp.diagonal_real hy,0,_,rfl⟩

variable {hp : Isotropic C P} {ν : Measure (Vertical C P)}

theorem Fourier.descended (F : Fourier hp ν) {f : Chart V → ℝ} (hf : Probe f) :
    ∃ φ ψ : SchwartzMap (Chart V) ℂ, Related hp ν φ ψ ∧
      (∀ x, RealElement C (chart.symm x) → fourier F.dX φ x = f x) ∧
      ∀ y, RealElement hp.adapted.space (chart.symm y) →
        fourier F.dY ψ (middlePoint hp y) = descend hp ν f y := by
  obtain ⟨φ,hφ⟩ := F.inversion f hf
  obtain ⟨ψ,he,hψ⟩ := F.restriction φ
  refine ⟨φ,ψ,he,hφ,?_⟩
  intro y hy
  have h := zero_block hp hy
  rw [hψ _ h,descend]
  apply integral_congr_ae
  refine Eventually.of_forall fun v ↦ ?_
  dsimp only
  rw [hφ _ (real_act v h.1)]
  simp only [act,middlePoint,LinearEquiv.symm_apply_apply,base]

end BMSZ.Theory.WavefrontRow.Incidence.Germs
