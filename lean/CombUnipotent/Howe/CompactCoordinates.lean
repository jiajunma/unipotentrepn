import CombUnipotent.Howe.CompactPoints

/-!
# A topology and continuous matrix coefficients on the compact preimage

The topology is specified by the matrix entries and the vacuum.
We will use this characterization when lifting one-parameter subgroups.
-/

noncomputable section
namespace BMSZ.AC

open Module Analysis.SectionTen.Moment OrbitFibre.Regular
open ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.HarishChandra

variable {V G X Y : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {Q : ClassicalSpace V} {s : Cover G Q}

structure CompactCoordinates (s : Cover G Q) [TopologicalSpace s.realCompact] : Prop where
  entries : ∀ u : Coordinate V, Continuous fun k : s.realCompact ↦ u (s.rep k.val).toLinearMap
  vacuum : Continuous fun k : s.realCompact ↦ s.vacuum k.val

theorem CompactCoordinates.polynomial [TopologicalSpace s.realCompact]
    (h : CompactCoordinates s) (p : Poly V) :
    Continuous fun k : s.realCompact ↦ ev (s.rep k.val).toLinearMap p :=
  PolynomialImage.continuous_eval _ (continuous_pi h.entries) p

theorem SheetCoefficient.continuous [TopologicalSpace s.realCompact] (h : CompactCoordinates s)
    {f : G → ℂ} (hf : SheetCoefficient s f) : Continuous fun k : s.realCompact ↦ f k.val := by
  obtain ⟨a,b,he⟩ := hf
  refine ((h.vacuum.inv₀ (fun k ↦ s.vacuum_ne k.val)).mul
    ((h.polynomial a).add (h.vacuum.mul (h.polynomial b)))).congr ?_
  intro k
  simp only [Pi.mul_apply, Pi.add_apply, Pi.inv_apply]
  rw [← he,inv_mul_cancel_left₀ (s.vacuum_ne _)]

theorem Rational.weak [TopologicalSpace s.realCompact] (h : CompactCoordinates s)
    {r : G →* Module.End ℂ X} (hr : Rational s r) :
    weakContinuous (r.comp s.realCompact.subtype) :=
  fun x l ↦ (hr.coefficient x l).continuous h

variable [FiniteDimensional ℂ V]

theorem ClassicalCover.topology (h : ClassicalCover s) :
    ∃ (_ : TopologicalSpace s.realCompact), IsTopologicalGroup s.realCompact ∧
      CompactSpace s.realCompact ∧ T2Space s.realCompact ∧
      SecondCountableTopology s.realCompact ∧ CompactCoordinates s := by
  obtain ⟨_,_,_,_,hc⟩ := Q.compact_topology
  let b := (finBasis ℂ (Module.End ℂ V)).equivFun
  let F := fun k : Q.compactGroup ↦ b k.val.toLinearMap
  have hF : Continuous F := continuous_pi fun i ↦ hc ((LinearMap.proj i).comp b.toLinearMap)
  have hi : Function.Injective F :=
    fun _ _ he ↦ Subtype.ext (LinearEquiv.toLinearMap_injective (b.injective he))
  have : SecondCountableTopology Q.compactGroup :=
    (hF.isClosedEmbedding hi).isEmbedding.isInducing.secondCountableTopology
  let _ := TopologicalSpace.induced (realPoint s) inferInstance
  have e : Topology.IsEmbedding (realPoint s) := ⟨.induced _,h.point_injective⟩
  have hp : Continuous s.compactProjection := e.continuous.fst
  have hv : Continuous fun k : s.realCompact ↦ s.vacuum k.val := e.continuous.snd
  have hm : ContinuousMul s.realCompact := by
    constructor
    apply e.continuous_iff.mpr
    have h₁ := (hp.comp (continuous_fst (Y := s.realCompact))).mul (hp.comp continuous_snd)
    have h₂ := (hv.comp (continuous_fst (Y := s.realCompact))).mul (hv.comp continuous_snd)
    exact (h₁.prodMk h₂).congr fun z ↦ Prod.ext (map_mul _ _ _).symm (map_mul _ _ _).symm
  have hn : ContinuousInv s.realCompact := by
    constructor
    apply e.continuous_iff.mpr
    refine (hp.inv.prodMk (hv.inv₀ fun k ↦ s.vacuum_ne k.val)).congr fun k ↦ Prod.ext
      (map_inv _ _).symm ?_
    change (s.vacuum k.val)⁻¹ = s.vacuum k.val⁻¹
    apply mul_left_cancel₀ (s.vacuum_ne k.val)
    rw [mul_inv_cancel₀ (s.vacuum_ne _),← map_mul,mul_inv_cancel,map_one]
  refine ⟨inferInstance,@IsTopologicalGroup.mk _ _ _ hm hn,?_,e.t2Space,
    e.isInducing.secondCountableTopology,⟨fun u ↦ (hc u).comp hp,hv⟩⟩
  constructor
  rw [e.isCompact_iff,Set.image_univ]
  exact h.compact_points hc

end BMSZ.AC
