import CombUnipotent.Homogeneous.AdmissibleTransport
import CombUnipotent.Analysis.IntegralCycleReflectionDatum

/-! # Half trace and genuineness of the actual stabilizer lines of Section 8 -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open scoped Classical Fibres

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {C : ClassicalSpace V} {s : Cover G C} {xs : DualPart}

open ClassicalSpace.PolarOrbit.Infinitesimal Graded
variable {O : OrbitRanks V xs} {i : O.points}
  {e : Cycle.Datum s (O.matrix i)}

theorem scalar_half_iff {χ : G → ℂ}
    {ρ : Stabilizer.groupAt s O i →* Module.End ℂ ℂ}
    (ha : ∀ g v, ρ g v = χ g.val • v) :
    HalfTrace s O i ρ ↔ HalfCharacter s (O.matrix i) χ := by
  constructor
  · intro h p hp k hk
    have he := h p hp k hk 1 LinearMap.id
    simp only [ha,id_apply,smul_eq_mul,mul_one] at he
    exact he
  intro h p hp k hk v l
  simp only [ha,map_smul]
  exact (h p hp k hk).mul_const (l v)

theorem line_kernel (hs : AC.ClassicalCover s) (e : Cycle.Datum s (O.matrix i)) :
    GenuineFibre s O i (Stabilizer.lineAction e) := by
  intro g hg v
  have he : e.action g = s.vacuum g := by
    have h : Central C (O.matrix i) (s.rep g) :=
      Stabilizer.central_at (⟨g,kernel_le s O i hg⟩ : Stabilizer.groupAt s O i)
    have h₁ : (⟨s.rep g,s.compact g,h⟩ : isotropy C (O.matrix i)) = 1 :=
      Subtype.ext (MonoidHom.mem_ker.mp hg)
    apply mul_left_cancel₀ (char_nonzero s.vacuum g)
    rw [← sq,vacuum_square_kernel hs hg]
    exact (unvacuum_at e.twist h).trans (by rw [h₁,map_one])
  change e.action g • v = _
  rw [he]

theorem line_half [FiniteDimensional ℂ V] (hs : AC.ClassicalCover s)
    (e : Cycle.Datum s (O.matrix i)) : HalfTrace s O i (Stabilizer.lineAction e) :=
  (scalar_half_iff (χ := e.action) (fun _ _ ↦ rfl)).mpr (half_character hs e)

theorem line_admissible [FiniteDimensional ℂ V] (hs : AC.ClassicalCover s)
    (e : Cycle.Datum s (O.matrix i)) : AdmissibleFibre s O i (Stabilizer.lineAction e) :=
  ⟨simple_scalar _,line_kernel hs e,line_half hs e⟩

end BMSZ.Homogeneous
