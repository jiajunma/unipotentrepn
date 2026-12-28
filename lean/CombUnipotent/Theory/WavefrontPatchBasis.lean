import CombUnipotent.Theory.WavefrontPatchTop

/-! # Euclidean measures on the three patch variables -/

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
  (W : PatchWindow hp N u v A c)

def radicalBasis (C : ClassicalSpace V) (P : Submodule ℂ V) :
    OrthonormalBasis (Fin (radicalDimension C P)) ℝ (realRadical C P) :=
  stdOrthonormalBasis ℝ (realRadical C P)

def PatchWindow.basis :
    Basis (Fin (radicalDimension C P) ⊕ Fin W.source.dim ⊕ Fin (radicalDimension C P))
      ℝ W.Parameters :=
  (radicalBasis C P).toBasis.prod ((modelBasis W.source.dim).prod (radicalBasis C P).toBasis)

theorem PatchWindow.basis_measure :
    W.basis.addHaar = (radicalLebesgue C P).prod
      ((modelBasis W.source.dim).addHaar.prod (radicalLebesgue C P)) := by
  rw [PatchWindow.basis,Basis.prod_addHaar,Basis.prod_addHaar,
    OrthonormalBasis.addHaar_eq_volume]

def CompactPatch.density (D : CompactPatch C P c) (z : realRadical C P) : ℝ :=
  c * (D.velocity z).jacobian

theorem CompactPatch.density_nonneg (D : CompactPatch C P c) (z : realRadical C P) :
    0 ≤ D.density z := mul_nonneg c.2 (D.velocity z).jacobian_pos.le

theorem CompactPatch.density_measurable (D : CompactPatch C P c) : Measurable D.density :=
  measurable_const.mul D.measurable_jacobian

def PatchWindow.weight (a : ℝ≥0) (p : W.Parameters) : ℝ :=
  W.source.weight p.2.1 * W.compact.density p.2.2 * a

theorem PatchWindow.weight_measurable (a : ℝ≥0) : Measurable (W.weight a) :=
  ((W.source.measurable_weight.comp (measurable_fst.comp measurable_snd)).mul
    (W.compact.density_measurable.comp (measurable_snd.comp measurable_snd))).mul measurable_const

end BMSZ.Theory.WavefrontRow.Incidence.Germs
