import CombUnipotent.Analysis.IntegralFockLie
import CombUnipotent.Analysis.IntegralFockAction

/-! # Commutation of Lie operators with polynomial actions on the other side -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized.PolynomialActions
open Module MvPolynomial BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit Regular
open scoped Classical TensorProduct

variable {V W G H ι : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [Group G] [Group H]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P}
  [Algebra (Poly V) (MvPolynomial ι ℂ)] [Algebra (Poly W) (MvPolynomial ι ℂ)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → MvPolynomial ι ℂ → MvPolynomial ι ℂ}
  {b : TargetMove (Poly V) (Poly W) H a}
  (U : PolynomialActions s t β a b)



open Fock

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [Fintype ι]
  (R : Fock.Oscillator P Q β) (hd : P.IsHoweDual Q) (ho : LinearMap.range β = P.polarization Q)

def linearAction (U : PolynomialActions s t β a b) (g : G) : Module.End ℂ (Pol ι) where
  toFun := a g
  map_add' := U.add g
  map_smul' := U.linear g

include ho

theorem left (g : G) (X : Module.End ℂ W) :
    Commute (U.linearAction g) (R.derived hd X 0) := by
  refine Quantization.conjugate (howeAction (1,s.rep g))
    (P.howeAction_mem_isometryGroup Q hd P.isometryGroup.one_mem (s.compact g).1) _ ?_ ?_
  · obtain ⟨q,hq,h⟩ := U.source g
    exact R.action (A := U.linearAction g) (c := s.vacuum g) (q := q) h
      (fun z ↦ by rw [hq,map_inv]; ext; simp [howeAction_apply]; rfl)
      hd ho
      (fun x ↦ (P.howeAction_mem_polarization_iff Q P.complexK.one_mem (s.compact g) x).mpr)
      (fun x ↦ (P.howeAction_mem_creation_iff Q P.complexK.one_mem (s.compact g) x).mpr)
      (P.homB_howeAction Q P.isometryGroup.one_mem (s.compact g).1)
  intro f
  ext x
  simp [lie_apply,howeAction_apply]
  rfl

include U
theorem right (hα : MomentAction V ι) (k : H) (Y : Module.End ℂ V) :
    Commute (coeffOp hα (b.move k)) (R.derived hd 0 Y) := by
  refine Quantization.conjugate (howeAction (t.rep k,1))
    (P.howeAction_mem_isometryGroup Q hd (t.compact k).1 Q.isometryGroup.one_mem) _ ?_ ?_
  · obtain ⟨q,hq,h⟩ := U.target k
    exact R.action (A := coeffOp hα (b.move k)) (c := t.vacuum k) (q := q) h
      (fun z ↦ by
        rw [hq,map_inv]
        ext x
        exact congrArg (β z) ((t.rep k).apply_symm_apply x))
      hd ho
      (fun x ↦ (P.howeAction_mem_polarization_iff Q (t.compact k) Q.complexK.one_mem x).mpr)
      (fun x ↦ (P.howeAction_mem_creation_iff Q (t.compact k) Q.complexK.one_mem x).mpr)
      (P.homB_howeAction Q (t.compact k).1 Q.isometryGroup.one_mem)
  intro f
  ext x
  simp [lie_apply,howeAction_apply]

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized.PolynomialActions
