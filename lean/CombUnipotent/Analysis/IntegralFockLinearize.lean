import CombUnipotent.Analysis.IntegralFockSchrodinger
import CombUnipotent.Analysis.IntegralFockLift
import CombUnipotent.Analysis.SymplecticCartan

/-! # The compact actions agree on every Fock vector -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized.PolynomialActions
open Module MvPolynomial BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open Fock Heisenberg Symplectic Fock.Schrodinger
open scoped Classical

variable {V W G H ι : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [Group G] [Group H]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : PolarOrbit.Cover G Q} {t : PolarOrbit.Cover H P}
  [Algebra (Poly V) (MvPolynomial ι ℂ)] [Algebra (Poly W) (MvPolynomial ι ℂ)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → MvPolynomial ι ℂ → MvPolynomial ι ℂ}
  {b : TargetMove (Poly V) (Poly W) H a}
  (U : PolynomialActions s t β a b)
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [Fintype ι]
  {l : ℕ} {hd : P.IsHoweDual Q}
  {D : Adapted (P.howeSpace Q hd) l} {R : Fock.Oscillator P Q β}
  {φ : Pol ι →ₗ[ℂ] Model l}

variable (hi : LinearMap.ker β = ⊥) (ho : LinearMap.range β = P.polarization Q)
  (h1 : φ 1 = Vacuum.vector l)
  (hφ : ∀ w p, φ (R.op w p) = op D w (φ p))

omit [Algebra (Poly V) (MvPolynomial ι ℂ)] [Algebra (Poly W) (MvPolynomial ι ℂ)] in
include hi ho hφ h1 in
theorem linearize {q : Module.End ℂ (ι → ℂ)} {c : ℂ}
    {g : P.realGroup} {h : Q.realGroup}
    (hg : g.val ∈ P.complexK) (hh : h.val ∈ Q.complexK)
    (B : Module.End ℂ (Pol ι)) (hp : Pull B q c)
    (hq : ∀ z, howeAction (g.val,h.val) (β (q z)) = β z)
    (T : Implementer l) (hT : ∀ x z, T.sym (Symplectic.point x z) =
      Symplectic.point (D.act (pair hd g h) x) z)
    (hv : T.op (Vacuum.vector l) = c • Vacuum.vector l) (p : Pol ι) :
    φ (B p) = T.op (φ p) := by
  have hb : B 1 = c • (1 : Pol ι) := by
    apply MvPolynomial.funext
    intro z
    rw [hp,← C_mul',map_mul,eval_C,map_one,map_one]
  refine Fock.Oscillator.realize_action hφ hd ho hi (howeAction (g.val,h.val)) B
    T.op.toLinearEquiv.toLinearMap ?_ (covariance D (pair hd g h) T hT) ?_ p
  · exact R.action (A := B) (c := c) (q := q) hp hq hd ho
      (fun x ↦ (P.howeAction_mem_polarization_iff Q hg hh x).mpr)
      (fun x ↦ (P.howeAction_mem_creation_iff Q hg hh x).mpr)
      (P.homB_howeAction Q hg.1 hh.1)
  change φ (B 1) = T.op (φ 1)
  rw [hb,map_smul,h1,hv]

variable {G' H' : Type*} [Group G'] [Group H'] [TopologicalSpace G'] [TopologicalSpace H']
  {σ : G' →* P.realGroup} {η : H' →* Q.realGroup}
  {A : Heisenberg.Oscillator (G' × H') l}
  (hA : Symplectic.Implements D σ η A)

include hi ho hφ h1 U hA

theorem linearize_source {k : G} {i : H'} (h : (η i).val = s.rep k)
    (hv : (A.atPoint (1,i)).op (Vacuum.vector l) = s.vacuum k • Vacuum.vector l)
    (p : Pol ι) : φ (a k p) = (A.atPoint (1,i)).op (φ p) := by
  obtain ⟨q,hq,hp⟩ := U.source k
  refine linearize hi ho h1 hφ (q := q) (g := σ 1) (h := η i)
    (by rw [map_one]; exact P.complexK.one_mem) (by rw [h]; exact s.compact k)
    (U.linearAction k) hp ?_ _ (hA (1,i)) hv p
  intro z
  rw [hq,map_one,h,map_inv]
  ext
  simp [howeAction_apply]
  rfl

theorem linearize_target (hα : MomentAction V ι) {k : H} {j : G'} (h : (σ j).val = t.rep k)
    (hv : (A.atPoint (j,1)).op (Vacuum.vector l) = t.vacuum k • Vacuum.vector l)
    (p : Pol ι) : φ (b.move k p) = (A.atPoint (j,1)).op (φ p) := by
  obtain ⟨q,hq,hp⟩ := U.target k
  refine linearize hi ho h1 hφ (q := q) (g := σ j) (h := η 1)
    (by rw [h]; exact t.compact k) (by rw [map_one]; exact Q.complexK.one_mem)
    (coeffOp hα (b.move k)) hp ?_ _ (hA (j,1)) hv p
  intro z
  rw [hq,map_one,h,map_inv]
  ext x
  exact congrArg (β z) ((t.rep k).apply_symm_apply x)

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized.PolynomialActions
