import CombUnipotent.Theory.SiegelSeedPositive

/-! # Reality of the compact grade determinant on the Siegel stabilizer -/

noncomputable section

namespace BMSZ.Theory.SiegelSeed
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Analysis.Symplectic Analysis.Heisenberg ClassicalSpace Analysis.Symplectic.Two
open Module

namespace Frame
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V} (D : Frame C)
open Real (exp)

def J : D.X →ₗ⋆[ℂ] D.X where
  toFun x := ⟨C.J x,D.stable x x.prop⟩
  map_add' x y := Subtype.ext (map_add C.J x.val y.val)
  map_smul' r x := Subtype.ext (map_smulₛₗ C.J r x.val)

theorem J_onto : Function.Surjective D.J := by
  intro x
  refine ⟨D.J ((C.ε*C.d) • x),Subtype.ext ?_⟩
  change C.J (C.J ((C.ε*C.d) • x.val)) = x.val
  rw [C.J_sq,smul_smul,mul_mul_mul_comm,C.ε_sq,C.d_sq,one_mul,one_smul]

def block {g : C.realGroup} (hg : Keeps D.X g) : End ℂ D.X :=
  g.val.toLinearMap.restrict (fun x hx ↦ hg x hx)

theorem intertwines {g : C.realGroup} (hg : Keeps D.X g) (hk : g.val ∈ C.compactGroup)
    (x : D.X) : D.grade (D.block hg x) = Fock.posK g hk (D.grade x) := by
  apply Subtype.ext
  change g.val x.val + (-Complex.I) • C.L (g.val x.val) =
    g.val (x.val + (-Complex.I) • C.L x.val)
  rw [map_add,map_smul,hk.2]

theorem det [FiniteDimensional ℂ V] {g : C.realGroup} (hg : Keeps D.X g)
    (hk : g.val ∈ C.compactGroup) :
    LinearMap.det (OrthogonalSum.positive C g) = LinearMap.det (D.block hg) := by
  have he : D.grade.toLinearMap.comp ((D.block hg).comp D.grade.symm.toLinearMap) =
      Fock.posK g hk := by
    refine LinearMap.ext fun v ↦ ?_
    change D.grade (D.block hg (D.grade.symm v)) = _
    rw [D.intertwines hg hk,LinearEquiv.apply_symm_apply]
  rw [← Fock.posK_det g hk,← he,LinearMap.det_conj]

theorem det_real [FiniteDimensional ℂ V] {g : C.realGroup} (hg : Keeps D.X g)
    (hk : g.val ∈ C.compactGroup) :
    conj (LinearMap.det (OrthogonalSum.positive C g)) =
      LinearMap.det (OrthogonalSum.positive C g) := by
  rw [D.det hg hk]
  exact Siegel.det_fixed D.J _ D.J_onto (fun x ↦ Subtype.ext (g.prop.2 x.val).symm)

end Frame

end BMSZ.Theory.SiegelSeed
