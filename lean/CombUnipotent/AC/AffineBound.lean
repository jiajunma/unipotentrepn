import CombUnipotent.AC.SliceEquivariant
import CombUnipotent.AC.SlicePoints
import CombUnipotent.AC.BundleLayers

/-! # Reading the finite bounded equivariant modules of the slice -/

noncomputable section
namespace BMSZ.AC.Affine
open Module Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open scoped Classical TensorProduct Fibres

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
  {M : Type} [AddCommGroup M] [Module ℂ M]

open Orbit Orbit.Levi
variable [FiniteDimensional ℂ V] [Module (Poly V) M] [IsScalarTower ℂ (Poly V) M]
  [Module (RingOf Q) M] [IsScalarTower ℂ (RingOf Q) M] [IsScalarTower (Poly V) (RingOf Q) M]
  {xs : DualPart}

/-- The full domain used to read cycles agrees with the three
conditions in JAMS §8.1 on the coordinate ring of the slice. -/
theorem bounded_iff (hs : ClassicalCover s) (hx : (shape Q xs).Nonempty)
    (k : G →* Module.End ℂ M) :
    (Mixed.classes s xs).valid (fun g ↦ (k g).toAddMonoidHom) ↔
      Equivariant (CoverRing.ring s) (action s) k ∧ Module.Finite (RingOf Q) M ∧
      ∃ n, power M ((sliceIdeal Q xs).map (restrict Q).toRingHom) n = ⊥ := by
  rw [Mixed.domain,Mixed.domain_iff,equivariant_iff,Mixed.local_iff hs,
    ← finite_iff (Q := Q),slice_rank hx]
  simp only [power_iff]
  constructor
  · rintro ⟨hn,hp,d,hr⟩
    exact ⟨⟨d,hr⟩,inferInstance,hp⟩
  · rintro ⟨⟨d,hr⟩,hf,hp⟩
    exact ⟨(on_slice Q M).noetherian,hp,d,hr⟩

end BMSZ.AC.Affine
