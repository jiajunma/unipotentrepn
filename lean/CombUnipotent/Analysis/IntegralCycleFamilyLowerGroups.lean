import CombUnipotent.Analysis.IntegralCycleFamilyLowerFock

/-! # The native second lift for the smaller quaternionic signatures -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open InductionStep BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open MeasureTheory QuotientDual Symplectic PolynomialImage Heisenberg
open scoped Classical Fibres
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

open SquareRoot
namespace Lower

variable {S A : ClassicalGroup} (a : S.CoverData) (d : A.CoverData)
  {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [IsTopologicalAddGroup X] [PolynormableSpace ℂ X] [FirstCountableTopology X]
  {r : A.G →* (X →L[ℂ] X)} {l : ℕ} {Ω : Oscillator (S.G × A.G) l}
  (D : Symplectic.DualPair S.native.defining A.native.defining Ω)
  (hn : Two.Normalized Ω a.standard.line d.standard.line)

include D hn in
/-- The auxiliary pair of integers only records the dimensions needed
by the polarization chart. No orbit or support on the first full lift
is prescribed. -/
theorem groups (hs : A.sig.dim ≤ S.sig.dim)
    (hu : Layers.Admits A.dk A.native.K.subtype r)
    {F : Layers A.V X} (g : Layers.Good (A.native.paths d.finite) A.native.K.subtype (⇑r) F)
    (hext : Cycle.Extends (src S A) (compact d.standard.line) g.compact)
    (hm : IrreducibleMultiplicity S.native.K.subtype (Symplectic.full Ω r))
    {k : ℕ} (hnk : A.sig.dim + 2 = k) :
    Smaller.{_,_,_,_,_,0,0,0,0} (S.native.paths a.finite) S.native.K.subtype k
      (Symplectic.full Ω r) := by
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
  let ns : DualPart := [S.sig.dim - A.sig.dim,A.sig.dim]
  have hd : DualPart.RegularDescent ns (finrank ℂ A.V) := by
    left
    simp [A.rank,ns]
  have ht : ns.sum = finrank ℂ S.V := by
    simp [S.rank,ns,Nat.sub_add_cancel hs]
  have c : Polarized S.space A.space ns u b := ⟨D.howe,hb,hk,fun _ ↦ rfl,hd,ht,rfl,rfl⟩
  have := hu.separated
  exact fock a.finite Ω d.finite (src_covers d.standard.line S)
    (agreement a.standard.line d.standard.line hn) D (Native.actions c (src S A) (tgt S A))
    c hu g hext hm hnk

/-- The last ambient signature is large enough for every lower
quaternionic summand, including the zero-dimensional one. -/
theorem size {xs : DualPart} {q : Signs}
    (h : (S.sig.p,S.sig.q) = finalSig .Cstar xs q)
    (hk : A.sig.dim + 2 = xs.sum) : A.sig.dim ≤ S.sig.dim := by
  have he := dimension S h
  simp only [S.rank,finalSig,SYD.eqPair,Prod.fst_add,Prod.snd_add,kappa,
    quaternionic,ite_true] at he
  omega

end Lower

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
