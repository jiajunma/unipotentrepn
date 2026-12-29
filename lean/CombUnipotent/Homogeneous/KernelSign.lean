import CombUnipotent.Homogeneous.SimpleTransport
import CombUnipotent.Homogeneous.ClassicalClasses

/-! # The genuine character on the entire kernel of the classical cover -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open scoped Classical Fibres

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {C : ClassicalSpace V} {s : Cover G C} {xs : DualPart}


variable {O : OrbitRanks V xs} {i : O.points}
  {X : Type} [AddCommGroup X] [Module ℂ X]

theorem vacuum_square_kernel (hs : AC.ClassicalCover s) {g : G} (hg : g ∈ s.rep.ker) :
    s.vacuum g ^ 2 = 1 := by
  obtain ⟨p,hp⟩ := hs.square
  rw [← hp,MonoidHom.mem_ker.mp hg,← map_one s.rep,hp,map_one,one_pow]

theorem vacuum_kernel (hs : AC.ClassicalCover s) {g : G} (hg : g ∈ s.rep.ker) (h : g ≠ 1) :
    s.vacuum g = -1 := by
  have he : s.vacuum g ^ 2 = (1 : ℂ)^2 := by rw [vacuum_square_kernel hs hg,one_pow]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he | he
  · exact (h (hs.faithful (Prod.ext (by simpa using MonoidHom.mem_ker.mp hg)
      (by simpa using he)))).elim
  exact he

/-- Genuine on the double cover. For a faithful matrix action this is automatic. -/
def GenuineFibre (s : Cover G C) (O : OrbitRanks V xs) (i : O.points)
    (ρ : Stabilizer.groupAt s O i →* Module.End ℂ X) : Prop :=
  ∀ g (hg : g ∈ s.rep.ker) v, ρ ⟨g,kernel_le s O i hg⟩ v = s.vacuum g • v

theorem genuine_iff (hs : AC.ClassicalCover s)
    (ρ : Stabilizer.groupAt s O i →* Module.End ℂ X) :
    GenuineFibre s O i ρ ↔
      ∀ g (hg : g ∈ s.rep.ker), g ≠ 1 → ∀ v, ρ ⟨g,kernel_le s O i hg⟩ v = -v := by
  constructor
  · intro h g hg hn v
    rw [h g hg,vacuum_kernel hs hg hn,neg_one_smul]
  intro h g hg v
  by_cases hn : g = 1
  · subst g
    change ρ 1 v = s.vacuum 1 • v
    rw [map_one,map_one,one_smul]
    rfl
  rw [h g hg hn,vacuum_kernel hs hg hn,neg_one_smul]

theorem genuine_linear (h : Function.Injective s.rep)
    (ρ : Stabilizer.groupAt s O i →* Module.End ℂ X) : GenuineFibre s O i ρ := by
  intro g hg v
  have he := h ((MonoidHom.mem_ker.mp hg).trans (map_one _).symm)
  subst g
  change ρ 1 v = s.vacuum 1 • v
  rw [map_one,map_one,one_smul]
  rfl

end BMSZ.Homogeneous
