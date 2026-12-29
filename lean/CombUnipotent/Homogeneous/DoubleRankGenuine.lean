import CombUnipotent.Homogeneous.DoubleRankFirstStatement
import CombUnipotent.Analysis.IntegralCycleReflectionWeak

/-! # The matching central character on every ordinary associated fibre -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open ClassicalSpace.PolarOrbit.Infinitesimal Graded
open scoped Classical Fibres TensorProduct
open Stabilizer SYD AC.Bundles

variable {V W U G H K : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
  [Group G] [Group H] [Group K]
  {C : ClassicalSpace V} {P : ClassicalSpace W} {R : ClassicalSpace U}
  {s : Cover G C} {t : Cover H P} {r : Cover K R}
  {xs ys zs : DualPart} {b : Analysis.Kind}

open OrbitFibre

variable [FiniteDimensional ℂ V]
  {X : Type} [AddCommGroup X] [Module (Analysis.SectionTen.Moment.Poly V) X] [Module ℂ X] [IsScalarTower ℂ (Analysis.SectionTen.Moment.Poly V) X]
  {v : G → X →+ X} {d : Compatible s v}
  {K' : Type} {ρ : K' → G} {w : K' → X →+ X}

omit [FiniteDimensional ℂ V] [IsScalarTower ℂ (Analysis.SectionTen.Moment.Poly V) X] in
/-- Algebraicity of the normalized symbol gives the matching
sign on the original module, including a nonfaithful cover. -/
theorem symbol_kernel (hs : AC.ClassicalCover s) (ha : d.Algebraic)
    {g : G} (hg : g ∈ s.rep.ker) (x : X) :
    v g x = s.vacuum g • x := by
  obtain ⟨F,_,he⟩ := ha x
  have h : d.twist g x = d.twist 1 x := by
    rw [← he,← he,MonoidHom.mem_ker.mp hg,map_one]
  rw [Compatible.twist_apply,Compatible.twist_apply,map_one,one_smul,d.one] at h
  calc
    v g x = s.vacuum g • (s.vacuum g • v g x) := by
      rw [← mul_smul,← sq,vacuum_square_kernel hs hg,one_smul]
    _ = _ := by rw [h]

theorem symbol_genuine (hs : AC.ClassicalCover s) (ha : d.Algebraic)
    (i : (orbitRanks C ys).points) :
    GenuineFibre s (orbitRanks C ys) i (Stabilizer.representation d i) := by
  intro g hg z
  let I := multiple X (Moment.point ((orbitRanks C ys).matrix i)).asIdeal
  obtain ⟨x,rfl⟩ := I.mkQ_surjective z
  change I.mkQ (v g x) = s.vacuum g • I.mkQ x
  rw [symbol_kernel hs ha hg,map_smul_of_tower]

theorem term_matching [Module.Finite (Analysis.SectionTen.Moment.Poly V) X] (hs : AC.ClassicalCover s)
    (ha : d.Algebraic) (i : (orbitRanks C ys).points) :
    AC.Bundles.extend hs ys (Stabilizer.term d i) ∈ matchingSector hs ys := by
  have := finite_fibre X ((orbitRanks C ys).matrix i)
  rw [Stabilizer.term_eq ha i]
  refine Submodule.subset_span ⟨Stabilizer.entry (Stabilizer.regular ha i),?_,rfl⟩
  intro g hg z
  let e := Stabilizer.coords (Fibre X ((orbitRanks C ys).matrix i))
  change e (Stabilizer.representation d i ⟨g,kernel_le s (orbitRanks C ys) i hg⟩ (e.symm z)) =
    s.vacuum g • z
  rw [symbol_genuine hs ha i g hg,map_smul]
  exact congrArg (fun u ↦ s.vacuum g • u) (e.apply_symm_apply z)

end BMSZ.Homogeneous
