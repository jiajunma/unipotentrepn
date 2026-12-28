import CombUnipotent.Theory.WavefrontColumnIdentity

/-! # Continuity of the positive weight on the quotient Levi -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms
open Analysis.RootDensity Analysis.Positive GoodIntegral.Directional
open MeasureTheory Filter Topology
open scoped Classical ContDiff ComplexConjugate

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  (u : F.Coordinates k)

theorem delta_continuous (d : TraceTests u) : Continuous (delta u) := by
  let S := u.frame.native.W.small
  let : SecondCountableTopology S := inferInstanceAs (SecondCountableTopology (S : Set U.G))
  let ds : Measure S := Measure.haar
  have hc : Continuous (fun z : LeviCover u ↦ includeBlock u z.2) :=
    (continuous_subtypeVal.comp continuous_snd).subtype_mk _
  apply (embedding_quotient u d (canonicalMeasure u d)).continuous_iff.mpr
  simp only [Function.comp_def,delta_apply]
  exact (ANCoordinates.modular_continuous ds).comp hc

theorem weight_continuous (d : TraceTests u) :
    Continuous (fun l ↦ (Real.sqrt (delta u l) : ℂ)) :=
  Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (delta_continuous u d))

theorem support_window {S : Set U.G} (hS : IsCompact S) :
    ∃ (L : Set (Levi u)) (N : Set u.frame.native.par.N),
      IsCompact L ∧ IsCompact N ∧ ∀ k : U.native.K, ∀ l : Levi u, ∀ n : u.frame.native.par.N,
        k.val⁻¹ * l.val * n.val * k.val ∈ S → l ∈ L ∧ n ∈ N := by
  let r (z : U.native.K × U.G) := z.1.val * z.2 * z.1.val⁻¹
  have hr : Continuous r := by unfold r;fun_prop
  have hc := (pair_proper u).isCompact_preimage ((isCompact_univ.prod hS).image hr)
  refine ⟨_,_,hc.image continuous_fst,hc.image continuous_snd,fun k l n h ↦ ?_⟩
  have hm : (l,n) ∈ pairMap u ⁻¹' (r '' (Set.univ ×ˢ S)) := by
    refine ⟨(k,_),⟨Set.mem_univ _,h⟩,?_⟩
    change k.val * (k.val⁻¹ * l.val * n.val * k.val) * k.val⁻¹ = l.val * n.val
    group
  exact ⟨⟨(l,n),hm,rfl⟩,⟨(l,n),hm,rfl⟩⟩

end BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
