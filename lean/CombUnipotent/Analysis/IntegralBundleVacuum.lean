import CombUnipotent.Analysis.IntegralBundleIncidence
import CombUnipotent.Analysis.IntegralMarkStarKernel

/-!
# The two vacuum characters on the intermediate cover

The first lift has its target character and the second lift has its own
source character. They can differ, even on the same group. On the kernel of
the common defining action their product is one. This proves the rank
identity at the second naive step for arbitrary first output fibres.
-/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit.Bundle
open Module LinearMap BMSZ.Orbit
open BMSZ.Analysis BMSZ.Analysis.SectionTen.Moment
open OrbitFibre OrbitFibre.Polarized
open Infinitesimal (StarVacuum)

variable {V W Z : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup Z] [Module ℂ Z] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  [FiniteDimensional ℂ Z] {C : ClassicalSpace V} {D : ClassicalSpace W} {P : ClassicalSpace Z}
  {f : V →ₗ[ℂ] W} {g : Z →ₗ[ℂ] V}
  {H G K : Type*} [Group H] [Group G] [Group K]
  {s : Cover G D} {t t' : Cover H C} {b : Cover K P}
  {M : Type*} [AddCommGroup M] [Module (Poly W) M] [Module ℂ M]
  [IsScalarTower ℂ (Poly W) M] {u : G → M →+ M}
  {d : Polarized.Compatible s u}

/-- Only the defining action is shared. -/
structure KernelPair (t t' : Cover H C) : Prop where
  common : t.rep = t'.rep
  vacua (k : H) : t.rep k = 1 → t'.vacuum k * t.vacuum k = 1

theorem grade_kernel {k : H} (hk : t.rep k = 1) : gradeDet C (t.rep k) 1 = 1 :=
  detOn_id fun _ _ ↦ by rw [hk]; rfl

omit [FiniteDimensional ℂ W] [FiniteDimensional ℂ Z] in
theorem KernelPair.cm {γ γ' : RootType} {w z w' z' : Signs}
    {η : G →* ℂ} {ν : H →* ℂ} {ξ : K →* ℂ}
    (v : Vacuum s t γ w z η ν) (v' : Vacuum t' b γ' w' z' ν ξ)
    (hc : γ = .C ∨ γ = .M) (hb : ¬ (γ' = .C ∨ γ' = .M))
    (he : t.rep = t'.rep) : KernelPair t t' := by
  refine ⟨he, fun k hk ↦ ?_⟩
  rw [v.cm hc, grade_kernel hk, one_zpow, mul_one, v'.bd hb, ← he, grade_kernel hk, one_zpow]

omit [FiniteDimensional ℂ V] in
theorem star_source_kernel (v : StarVacuum s t) {i : G} (hi : s.rep i = 1) :
    s.vacuum i = 1 := by
  rcases D.d_cases with hd|hd
  · exact (v.2 hd).1 i
  · rw [(v.1 hd).1 i, grade_kernel hi, one_zpow]

omit [FiniteDimensional ℂ W] in
theorem star_target_kernel (v : StarVacuum s t) {k : H} (hk : t.rep k = 1) :
    t.vacuum k = 1 := by
  rcases D.d_cases with hd|hd
  · rw [(v.2 hd).2 k, grade_kernel hk, one_zpow]
  · exact (v.1 hd).2 k

omit [FiniteDimensional ℂ W] [FiniteDimensional ℂ Z] in
theorem KernelPair.star (v : StarVacuum s t) (v' : StarVacuum t' b)
    (he : t.rep = t'.rep) : KernelPair t t' := by
  refine ⟨he, fun k hk ↦ ?_⟩
  rw [star_target_kernel v hk, mul_one]
  apply star_source_kernel v'
  rwa [← he]

omit [FiniteDimensional ℂ W] [FiniteDimensional ℂ V] in
theorem identity_match (s : Cover G D) (f : V →ₗ[ℂ] W) {k : H} (hk : t.rep k = 1) :
    s.Matches t f 1 k := by
  intro x
  rw [map_one,hk]
  rfl

omit [FiniteDimensional ℂ W] in
theorem fibre_at_one (d : Polarized.Compatible s u) {y : Module.End ℂ W}
    (h : (s.rep (1 : G)⁻¹).conj y = y) (x : Fibre M y) :
    d.fibre h x = x := by
  induction x using Quotient.inductionOn with
  | h z =>
    exact congrArg (fun w : M ↦ (multiple M (point y).asIdeal).mkQ w) (d.one z)

omit [FiniteDimensional ℂ W] in
theorem unit_scalar (d : Polarized.Compatible s u) {k : H}
    (m : s.Matches t f 1 k) (x : Output d t f) :
    actionAt d m x = t.vacuum k • x := by
  obtain ⟨y,rfl⟩ := (moving (d.joint t f)).mkQ_surjective x
  rw [action_mk, map_one, mul_one, fibre_at_one]
  exact (moving (d.joint t f)).mkQ.map_smul (t.vacuum k) y

omit [FiniteDimensional ℂ W] in
theorem scalar_at_kernel (d : Polarized.Compatible s u) {k : H} {i : G}
    (hk : t.rep k = 1) (m : s.Matches t f i k) (x : Output d t f) :
    actionAt d m x = t.vacuum k • x := by
  rw [independent d m (identity_match s f hk)]
  exact unit_scalar d _ x

variable {ys : DualPart}

namespace KernelPair
variable (q : KernelPair t t') (r : Incident P C ys g) (hn : finrank ℂ V = ys.tail.sum)

include q r hn in
theorem trivial_rep (l : t'.stabilizer g) : t.rep l.val = 1 := by
  rw [q.common]
  exact no_complement r.kernel (by rw [r.defect, hn, Nat.sub_self]) l

omit [FiniteDimensional ℂ W] in
include q r hn in
theorem acts_trivially (d : Polarized.Compatible s u) (l : t'.stabilizer g) {i : G}
    (m : s.Matches t f i l.val) :
    t'.vacuum l.val • actionAt d m = 1 := by
  have hk := q.trivial_rep r hn l
  apply LinearMap.ext
  intro x
  rw [LinearMap.smul_apply, scalar_at_kernel d hk m, ← mul_smul, q.vacua _ hk, one_smul]
  rfl

/-- The second stabilizer acts through its own vacuum times the
action on the first quotient. The partner chosen here can be replaced by
any matching source lift by the previous theorem. -/
def returnAction (d : Polarized.Compatible s u) (f : V →ₗ[ℂ] W) :
    t'.stabilizer g →* Module.End ℂ (Output d t f) where
  toFun l := t'.vacuum l.val • actionAt d (identity_match s f (q.trivial_rep r hn l))
  map_one' := q.acts_trivially r hn d _ _
  map_mul' l j := by
    rw [q.acts_trivially r hn, q.acts_trivially r hn, q.acts_trivially r hn, mul_one]

/-- Second coinvariants at a naive return are the full first output. -/
def returnEquiv (d : Polarized.Compatible s u) (f : V →ₗ[ℂ] W) :
    (Output d t f ⧸ moving (q.returnAction r hn d f)) ≃ₗ[ℂ] Output d t f :=
  OrbitFibre.Bundle.trivialEquiv fun l ↦
    q.acts_trivially r hn d l (identity_match s f (q.trivial_rep r hn l))

omit [FiniteDimensional ℂ W] in
theorem return_rank (d : Polarized.Compatible s u) (f : V →ₗ[ℂ] W) :
    finrank ℂ (Output d t f ⧸ moving (q.returnAction r hn d f)) =
      finrank ℂ (Output d t f) :=
  (q.returnEquiv r hn d f).finrank_eq

end KernelPair

end BMSZ.ClassicalSpace.PolarOrbit.Bundle
