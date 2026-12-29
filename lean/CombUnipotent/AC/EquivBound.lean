import CombUnipotent.AC.EquivSymbols

/-! # Two projections starting at any equivariantly isomorphic realization -/

noncomputable section

namespace BMSZ.AC
open Module Orbit Orbit.Levi Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped Classical TensorProduct

variable {V W X G H ι : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [Group G] [Group H] [Fintype ι]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P}
  [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
  (Z : Model s t α β b)
  {Y : Type} [AddCommGroup Y] [Module ℂ Y] {xs ys : DualPart}

open OrbitFibre Cycle Cayley.KS
open Homogeneous hiding Poly
open scoped Fibres

variable [SMulCommClass (Poly V) (Poly W) (Pol ι)] [IsScalarTower ℂ (Poly V) (Pol ι)]
  [IsScalarTower ℂ (Poly W) (Pol ι)] [SMulCommClass (Poly V) ℂ (Pol ι)]
  {L : KGroup s (DualPart.momentDescent xs (finrank ℂ V)) →+ KGroup (dualCover t) xs}
  (hs : ClassicalCover s) (ht : ClassicalCover t)
  (M : HC s X) (N : HC t Y)

namespace Bundles

/-- The full lift in a specified realization. Neither subsequent map is
assumed to respect a pre-existing choice of filtrations. -/
def Estimate (xs : DualPart)
    (u : GroupOf s (DualPart.momentDescent xs (finrank ℂ V)) →ₗ[ℂ] GroupOf (dualCover t) xs) :
    Prop :=
  let ys := DualPart.momentDescent xs (finrank ℂ V)
  (∀ U : HC.Filtration N, U.Supported xs) ∧
  (∀ (F : HC.Filtration M) (U : HC.Filtration N),
    F.Supported ys ∧ cycle hs ys F.good.graded ∈ Homogeneous.actual (orbitBundles s ys) ∧
    U.targetCycle ht xs ∈ Homogeneous.actual (orbitBundles (dualCover t) xs) ∧
    (classOrder (orbitBundles (dualCover t) xs)).le
      (U.targetCycle ht xs) (u (cycle hs ys F.good.graded))) ∧
  ∀ (R J : Type) [AddCommGroup R] [Module ℂ R] [AddCommGroup J] [Module ℂ J]
    (S : HC t R) (I : HC t J) (p : HC.Projection N S) (q : HC.Projection S I),
    S.FiniteLength ∧ I.FiniteLength ∧ (HC.sub p.respects.ker).FiniteLength ∧
    (HC.sub q.respects.ker).FiniteLength ∧
    ∀ (F : HC.Filtration M) (U : HC.Filtration N) (A : HC.Filtration S)
      (B : HC.Filtration I) (K : HC.Filtration (HC.sub p.respects.ker))
      (D : HC.Filtration (HC.sub q.respects.ker)),
      Measurements Z hs ht M N p q F U A B K D xs u

theorem estimate_equiv (hL : OnGenerators L)
    (h : DualPart.RegularDescent xs (finrank ℂ V)) (hx : (shape P xs).Nonempty)
    (hm : M.FiniteLength) (hp : M.bounded (DualPart.momentDescent xs (finrank ℂ V)))
    (hn : N.FiniteLength) (T : HC t (Z.Full M)) (hr : Z.Realizes M T)
    (E : Z.Full M ≃ₗ[ℂ] Y) (he : HC.Respects T N E.toLinearMap) :
    Estimate Z hs ht M N xs (transferComplex hs ht L) := by
  obtain ⟨U₀⟩ := HC.filtration_nonempty (Z.finite_on_realization hs ht M hm T hr)
  refine ⟨Z.supported_equiv hs ht hx (regular_inclusion Z.chart.dual h hx) M hm hp T hr N E he,
    ?_,?_⟩
  · intro F U
    have hF := F.supported_of_bounded hp
    obtain ⟨vf,_,h₀,le⟩ :=
      arbitrary_upper Z hs ht hL h hx M T hr F.good F.agrees U₀.good U₀.agrees hF
    obtain ⟨hu,e⟩ := he.equiv_cycle ht hx U₀ U h₀
    refine ⟨hF,cycle_actual hs vf,U.actual_target ht hu,?_⟩
    rw [← e]
    exact le
  intro R J _ _ _ _ S I p q
  obtain ⟨hk,ha⟩ := p.length hn
  obtain ⟨hd,hb⟩ := q.length ha
  refine ⟨ha,hb,hk,hd,?_⟩
  intro F U A B K D
  exact measurements_of_cycle Z hs ht M N p q F U A B K D T U₀ hr
    (he.equiv_cycle ht hx U₀ U) hL h hx (F.supported_of_bounded hp)

end Bundles

end BMSZ.AC
