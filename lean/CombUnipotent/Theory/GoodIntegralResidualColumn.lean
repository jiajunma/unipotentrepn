import CombUnipotent.Theory.GoodIntegralResidualFock

/-! # Appending a column for one full lift without sorting -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Residual
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep Analysis.SectionTen.Moment
open Analysis.SectionTen.Moment.Cycle Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open MeasureTheory QuotientDual Symplectic PolynomialImage Heisenberg
open scoped Classical Fibres
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

open SquareRoot FullBound

variable {S A : ClassicalGroup} (a : S.CoverData) (d : A.CoverData)
  {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [PolynormableSpace ℂ X] [FirstCountableTopology X]
  {r : A.G →* (X →L[ℂ] X)} {l : ℕ} {Ω : Oscillator (S.G × A.G) l}
  (D : Symplectic.DualPair S.native.defining A.native.defining Ω)
  (hn : Two.Normalized Ω a.standard.line d.standard.line)

include D hn in
/-- A list of rank bounds suffices. Its new first entry may be zero,
or smaller than the next one. -/
theorem column (hs : A.sig.dim ≤ S.sig.dim)
    (hu : Layers.Admits A.dk A.native.K.subtype r)
    {F : Layers A.V X} (g : Layers.Good (A.native.paths d.finite) A.native.K.subtype (⇑r) F)
    (hext : Cycle.Extends (src S A) (compact d.standard.line) g.compact)
    {ys : DualPart} (hys : ys.sum = A.sig.dim)
    {m : ℕ} (hm : power F.Gr (output A.space ys) m = ⊥) :
    ∃ L, Layers.Good (S.native.paths a.finite) S.native.K.subtype (⇑(Symplectic.full Ω r)) L ∧
      ∃ n, power L.Gr (output S.space ((S.sig.dim - A.sig.dim) :: ys)) n = ⊥ := by
  let W := S.space.polarization A.space
  let I := Fin (finrank ℂ W)
  let f : (I → ℂ) ≃ₗ[ℂ] W := (Module.finBasis ℂ W).equivFun.symm
  let b := W.subtype.comp f.toLinearMap
  let u := (S.space.bilAdjoint A.space).comp b
  let _ := (pullback u b).toAlgebra
  let _ := (pullback b u).toAlgebra
  have h₁ := SquareRoot.towers u b
  have h₂ := SquareRoot.towers b u
  have hb : LinearMap.range b = W := by
    unfold b
    rw [LinearMap.range_comp,LinearMap.range_eq_top.mpr f.surjective,Submodule.map_top,
      Submodule.range_subtype]
  have hk : LinearMap.ker b = ⊥ :=
    LinearMap.ker_eq_bot.mpr (W.subtype_injective.comp f.injective)
  let ns : DualPart := (S.sig.dim - A.sig.dim) :: ys
  have hd : DualPart.RegularDescent ns (finrank ℂ A.V) := by
    left
    simp [A.rank,ns,hys]
  have ht : ns.sum = finrank ℂ S.V := by
    simp [S.rank,ns,hys,Nat.sub_add_cancel hs]
  have c : Polarized S.space A.space ns u b := ⟨D.howe,hb,hk,fun _ ↦ rfl,hd,ht,rfl,rfl⟩
  have := hu.separated
  have hm' : power F.Gr (input A.space ns) m = ⊥ := by
    simpa [ns,Polarized.input,Polarized.output,DualPart.momentDescent,A.rank,hys] using hm
  exact fock_power (t := tgt S A) a.finite Ω d.finite (src_covers d.standard.line S)
    (tgt_covers a.standard.line A)
    (agreement a.standard.line d.standard.line hn) D (Native.actions c (src S A) (tgt S A))
    c hu g hext hm'

end BMSZ.Theory.GoodIntegral.Residual
