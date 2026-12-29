import CombUnipotent.AC.SliceModules
import CombUnipotent.AC.SliceDescent
import CombUnipotent.AC.SliceRegular

/-! # The tensor condition on the actual slice and both polynomial coefficients -/

noncomputable section
namespace BMSZ.AC.Affine
open Module Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open scoped Classical TensorProduct

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
  {M : Type} [AddCommGroup M] [Module ℂ M]

variable [Module (Poly V) M]

def rep {v : G → M →+ M} (d : Compatible s v) : G →* Module.End ℂ M where
  toFun := compactOp d
  map_one' := LinearMap.ext d.one
  map_mul' g k := LinearMap.ext (d.mul g k)

variable [FiniteDimensional ℂ V] [Module (RingOf Q) M] [IsScalarTower ℂ (RingOf Q) M]
  [IsScalarTower (Poly V) (RingOf Q) M]

theorem equivariant_iff (s : Cover G Q) (k : G →* Module.End ℂ M) :
    Equivariant (CoverRing.ring s) (action s) k ↔
      Compatible s (fun g ↦ (k g).toAddMonoidHom) ∧ Mixed.LocallyAlgebraic s k := by
  rw [tensor_iff]
  constructor
  · rintro ⟨_,hr,h⟩
    refine ⟨⟨fun x ↦ LinearMap.congr_fun (map_one k) x,
      fun g l x ↦ LinearMap.congr_fun (map_mul k g l) x,
      fun g c x ↦ map_smul (k g) c x,?_⟩,hr⟩
    intro g p x
    have he := h g (restrict Q p) x
    rw [acts,action_restrict,acts] at he
    exact he
  · rintro ⟨d,hr⟩
    refine ⟨regular s,hr,fun g a x ↦ ?_⟩
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ (vanish Q) a
    change k g (restrict Q p • x) = action s g (restrict Q p) • k g x
    rw [acts,action_restrict,acts]
    exact d.semi g p x

/-- Every equivariant action in the polynomial presentation descends
with the same operators. The test works on both sheets. -/
theorem rep_iff (hs : ClassicalCover s) {v : G → M →+ M} (d : Compatible s v) :
    Equivariant (CoverRing.ring s) (action s) (rep d) ↔ Rational s (compactOp d) := by
  rw [equivariant_iff,← Mixed.local_iff hs]
  exact ⟨fun h ↦ h.2,fun h ↦ ⟨d,h⟩⟩

end BMSZ.AC.Affine
