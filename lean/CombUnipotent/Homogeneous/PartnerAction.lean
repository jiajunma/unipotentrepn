import CombUnipotent.Homogeneous.SquareEntry
import CombUnipotent.Homogeneous.OrbitSummand
import CombUnipotent.AC.Partners

/-! # The full stabilizer acts on a quotient of a line by the matched scalar -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open ClassicalSpace.PolarOrbit.Infinitesimal Graded
open scoped Classical Fibres TensorProduct

variable {V W G H : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [Group G] [Group H] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {P : ClassicalSpace W} {s : Cover G C} {t : Cover H P}
  {xs ys : DualPart} {b : Analysis.Kind}
  {i : (orbitRanks C ys).points} {j : (orbitRanks P xs).points}
  {f : W →ₗ[ℂ] V}

/-- Formula (4.18) on every partner above the given joint point. -/
def PartnerAction (s : Cover G C) (t : Cover H P) (f : W →ₗ[ℂ] V)
    (χ : G → ℂ) (B : AC.Generator (dualCover t) xs) : Prop :=
  ∀ k : Stabilizer.groupAt (dualCover t) (orbitRanks P xs) B.base,
    ∀ g : G, s.Matches t f g k.val → ∀ v : B.space,
      B.action k v = (t.vacuum k.val * s.vacuum g * χ g) • v

variable {A : AC.Generator s ys} {B : AC.Generator (dualCover t) xs}
  {χ : G → ℂ}

theorem JointQuotient.partner (h : JointQuotient A j f B)
    (hf : f ∈ AC.incident P C A.base j)
    (ha : ∀ g v, A.action g v = χ g.val • v) :
    PartnerAction s t f χ B := by
  obtain ⟨hj,q,hq,_,hd⟩ := h
  subst j
  intro k g hg v
  obtain ⟨x,rfl⟩ := hq v
  let u : Stabilizer.groupAt s (orbitRanks C ys) A.base :=
    ⟨g,AC.Joint.source_mem hf hg⟩
  have he := hd k u hg x
  rw [ha,map_smul,← mul_smul] at he
  exact he

theorem JointQuotient.rank (h : JointQuotient A j f B)
    (ha : finrank ℂ A.space = 1) [Nontrivial B.space] :
    finrank ℂ B.space = 1 := by
  obtain ⟨_,q,hq,_⟩ := h
  exact le_antisymm ((finrank_le_finrank_of_surjective hq).trans ha.le) Module.finrank_pos

omit [FiniteDimensional ℂ V] in
theorem PartnerAction.genuine (h : PartnerAction s t f χ B) (ht : AC.ClassicalCover t)
    (hχ : χ 1 = 1) :
    GenuineFibre (dualCover t) (orbitRanks P xs) B.base B.action := by
  intro k hk v
  have hk' : k ∈ t.rep.ker := hk
  have hm : s.Matches t f 1 k := by
    intro x
    rw [map_one,MonoidHom.mem_ker.mp hk']
    rfl
  have hv : t.vacuum k = t.vacuum k⁻¹ := by
    apply mul_left_cancel₀ (char_nonzero t.vacuum k)
    rw [← sq,vacuum_square_kernel ht hk',← map_mul,mul_inv_cancel,map_one]
  rw [h _ 1 hm,map_one,hχ,mul_one,mul_one]
  exact congrArg (· • v) hv

end BMSZ.Homogeneous
