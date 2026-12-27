import CombUnipotent.Analysis.IntegralPolarSummand

/-! # Algebraicity on actual powers and their successive quotients -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized
open Module BMSZ.Orbit MvPolynomial BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open scoped Classical TensorProduct

universe u w
variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
  {Q : ClassicalSpace V} {xs : DualPart} {s : Cover G Q}
  {M : Type u} [AddCommGroup M] [Module (Poly V) M] [Module ℂ M] [IsScalarTower ℂ (Poly V) M]
  {v : G → M →+ M} {d : Compatible s v}
  {I : Ideal (Poly V)} {S : Submodule (Poly V) M}

namespace Compatible

theorem subspace (d : Compatible s v) (hs : Stable v S) : Compatible s hs.restrict where
  one := fun _ ↦ Subtype.ext (d.one _)
  mul := fun g h _ ↦ Subtype.ext (d.mul g h _)
  linear := fun g c _ ↦ Subtype.ext (d.linear g c _)
  semi := fun g p _ ↦ Subtype.ext (d.semi g p _)

theorem quotient (d : Compatible s v) (hs : Stable v S) : Compatible s hs.modulo where
  one y := by
    obtain ⟨m,rfl⟩ := S.mkQ_surjective y
    exact congrArg S.mkQ (d.one m)
  mul g h y := by
    obtain ⟨m,rfl⟩ := S.mkQ_surjective y
    exact congrArg S.mkQ (d.mul g h m)
  linear g c y := by
    obtain ⟨m,rfl⟩ := S.mkQ_surjective y
    exact congrArg S.mkQ (d.linear g c m)
  semi g p y := by
    obtain ⟨m,rfl⟩ := S.mkQ_surjective y
    exact congrArg S.mkQ (d.semi g p m)

theorem layer (d : Compatible s v) (h : Preserves v I) (n : ℕ) :
    Compatible s (h.action n) :=
  (d.subspace (h.powers n)).quotient (h.multiple_stable n)

theorem Algebraic.subspace (ha : d.Algebraic) (hs : Stable v S) :
    (d.subspace hs).Algebraic := by
  have hd : OrbitFibre.Algebraic s d.twist := ha
  have hi : Invariant d.twist (S.restrictScalars ℂ) :=
    fun g m hm ↦ Submodule.smul_mem _ (s.vacuum g) (hs g m hm)
  exact hd.restrict hi

theorem Algebraic.quotient (ha : d.Algebraic) (hs : Stable v S) :
    (d.quotient hs).Algebraic := by
  intro y
  obtain ⟨m,rfl⟩ := S.mkQ_surjective y
  obtain ⟨F,hF,h⟩ := ha m
  refine ⟨_,hF.post (S.mkQ.restrictScalars ℂ),fun g ↦ ?_⟩
  rw [h,d.twist_apply,map_smul]
  rfl

theorem Algebraic.layer (ha : d.Algebraic) (h : Preserves v I) (n : ℕ) :
    (d.layer h n).Algebraic :=
  (ha.subspace (h.powers n)).quotient (h.multiple_stable n)

end Compatible

def firstFibre {x : Module.End ℂ V} (M : Type u) [AddCommGroup M] [Module (Poly V) M]
    (h : I ≤ (point x).asIdeal) : Fibre (Layer M I 0) x ≃ₗ[Poly V] Fibre M x := by
  let B := power M I 0
  let e := LinearEquiv.ofTop B (power_zero M I)
  refine (layerFibre M h 0).trans
    (Submodule.Quotient.equiv _ _ e ?_)
  unfold multiple
  rw [Submodule.map_smul'',Submodule.map_top,LinearMap.range_eq_top.mpr e.surjective]

theorem firstFibre_mk {x : Module.End ℂ V} (M : Type u) [AddCommGroup M] [Module (Poly V) M]
    (h : I ≤ (point x).asIdeal) (y : power M I 0) :
    firstFibre M h ((multiple _ (point x).asIdeal).mkQ ((multiple _ I).mkQ y)) =
      (multiple _ (point x).asIdeal).mkQ y.val := rfl

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized
