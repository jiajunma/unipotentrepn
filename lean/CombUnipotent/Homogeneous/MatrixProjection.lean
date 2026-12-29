import CombUnipotent.Homogeneous.GenuineBundle

/-! # The projection to the full matrix stabilizer and the vacuum twist -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open scoped Classical Fibres

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {C : ClassicalSpace V} {s : Cover G C} {xs : DualPart}

open ClassicalSpace.PolarOrbit.Infinitesimal Graded
variable {O : OrbitRanks V xs} {i : O.points}
  {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {ρ : Stabilizer.groupAt s O i →* Module.End ℂ X}

abbrev MatrixGroup (C : ClassicalSpace V) (O : OrbitRanks V xs) (i : O.points) :=
  isotropy C (O.matrix i)

def matrixProjection (s : Cover G C) (O : OrbitRanks V xs) (i : O.points) :
    Stabilizer.groupAt s O i →* MatrixGroup C O i where
  toFun g := ⟨s.rep g.val,g.property⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' g h := Subtype.ext (map_mul s.rep g.val h.val)

theorem matrixProjection_onto (s : Cover G C) (O : OrbitRanks V xs) (i : O.points) :
    Function.Surjective (matrixProjection s O i) := by
  intro g
  obtain ⟨a,ha⟩ := s.onto _ g.property.1
  have hg : a ∈ Stabilizer.groupAt s O i := by
    change s.rep a ∈ MatrixGroup C O i
    rw [ha]
    exact g.property
  exact ⟨⟨a,hg⟩,Subtype.ext ha⟩

def vacuumTwist (ρ : Stabilizer.groupAt s O i →* Module.End ℂ X) :
    Stabilizer.groupAt s O i →* Module.End ℂ X where
  toFun g := s.vacuum g.val • ρ g
  map_one' := by rw [Subgroup.coe_one,map_one,map_one,one_smul]
  map_mul' g h := by
    rw [Subgroup.coe_mul,map_mul,map_mul,smul_mul_assoc,mul_smul_comm,smul_smul]

theorem twist_kernel (hs : AC.ClassicalCover s) (h : GenuineFibre s O i ρ)
    {g : Stabilizer.groupAt s O i} (hg : s.rep g.val = 1) : vacuumTwist ρ g = 1 := by
  have h₀ : g.val ∈ s.rep.ker := MonoidHom.mem_ker.mpr hg
  apply LinearMap.ext
  intro v
  change s.vacuum g.val • ρ g v = v
  rw [show ρ g v = s.vacuum g.val • v from h g.val h₀ v,
    ← mul_smul,← sq,vacuum_square_kernel hs h₀,one_smul]

theorem twist_equal (hs : AC.ClassicalCover s) (h : GenuineFibre s O i ρ)
    {g j : Stabilizer.groupAt s O i} (he : s.rep g.val = s.rep j.val) :
    vacuumTwist ρ g = vacuumTwist ρ j := by
  have h₀ : s.rep (g*j⁻¹).val = 1 := by
    rw [Subgroup.coe_mul,Subgroup.coe_inv,map_mul,map_inv,he,mul_inv_cancel]
  calc
    _ = vacuumTwist ρ ((g*j⁻¹)*j) := by rw [inv_mul_cancel_right]
    _ = _ := by rw [map_mul,twist_kernel hs h h₀,one_mul]

end BMSZ.Homogeneous
