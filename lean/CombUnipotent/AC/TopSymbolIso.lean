import CombUnipotent.AC.GradedTorsion
import CombUnipotent.AC.SymbolLocalization

/-! # The weighted map on every top rank open -/

noncomputable section

namespace BMSZ.AC.Model
open Module Orbit Orbit.Levi Analysis.SectionTen.Moment Fock OrbitFibre OrbitFibre.Polarized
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

variable [SMulCommClass (Poly V) (Poly W) (Pol ι)] [IsScalarTower ℂ (Poly V) (Pol ι)]
  [IsScalarTower ℂ (Poly W) (Pol ι)] [SMulCommClass (Poly V) ℂ (Pol ι)]

open Homogeneous hiding Poly
open Cycle Cayley.KS
open scoped Fibres

variable {xs : DualPart} (hs : ClassicalCover s) (ht : ClassicalCover t)
  (hv : Stabilizer.VacuumSquares s t Q.gradingSignature P.gradingSignature)
  (h : DualPart.RegularDescent xs (finrank ℂ V)) (he : finrank ℂ V - xs.tail.sum ≤ 1)
  (hx : (shape P xs).Nonempty) {M : HC s X}
  (hb : M.bounded (DualPart.momentDescent xs (finrank ℂ V)))

open Filtered

include hv hs h he hb in
/-- The comparison is an isomorphism on fractions. The denominator may
range over any multiplicative set containing a rank product at this point. -/
theorem top_symbol_iso (F : HC.Filtration M)
    {x : Module.End ℂ W} (hx : x ∈ shape P xs) {q : Poly W} (hq : RankProduct xs x q)
    (S : Submonoid (Poly W)) (hm : q ∈ S) :
    ∃ e : LocalizedModule S (Theta (Poly V) (Poly W) a F.good.graded) ≃ₗ[Localization S]
        LocalizedModule S (Z.imageRaising F).layers.Gr,
      ∀ z u, e (LocalizedModule.mk z u) = LocalizedModule.mk (Z.weightedMap F z) u := by
  obtain ⟨_,hf,_⟩ := Z.lift_good M hs.sheets F.good F.agrees
  have bij : Function.Bijective (fractionMap S (Z.weightedMap F)) := by
    apply localized_bijective S _ hf
    intro z hz
    obtain ⟨n,hn⟩ := Z.graded_kernel_torsion F hv hs h he hb hx hq z hz
    exact ⟨⟨q ^ n,S.pow_mem hm n⟩,hn⟩
  exact ⟨LinearEquiv.ofBijective _ bij,fun z u ↦ fractionMap_mk S (Z.weightedMap F) z u⟩

end BMSZ.AC.Model
