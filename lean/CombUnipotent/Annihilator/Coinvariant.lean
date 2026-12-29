import CombUnipotent.Annihilator.Average
import CombUnipotent.Annihilator.Cutoff
import CombUnipotent.Continuation.Coinvariants

/-!
# The kernel of evaluation from a second virtual shift

The point need not be dominant. No labelling of the real basis by
primitive ideals and no sign calculation is required.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module RealTorus.Coherent Representation
open scoped Classical

variable {G H L V K : Type} [Group G] [Group H] [Group K] [AddCommGroup L]
  [AddCommGroup V] [Module ℂ V] {A : Coset G L} {ρ : Representation ℂ G V}
  {P : Chart A ρ} {B : Weights A H}

/-- The finite group K has image exactly the stabilizer of μ. -/
def Stabilizes (A : Coset G L) (μ : L) (φ : K →* G) : Prop :=
  ∀ g : G, A.act g μ = μ ↔ ∃ k : K, φ k = g

variable [Fintype G] [Fintype H]

/-- The stabilizer sum of a vector with zero value is zero.
Use a separating regular parameter only on the target side. -/
theorem Shifts.sum_zero (T : Shifts P B)
    {q : L} (reg : Function.Injective fun u ↦ A.act u q)
    (μ : L) (x : V) (hx : P.value μ x = 0) :
    ∑ u ∈ Finset.univ.filter (fun u ↦ A.act u μ = A.act (1 : G) μ), ρ u x = 0 := by
  obtain ⟨n,hq,hμ⟩ := B.common q q μ T.d T.ray
  let η := q+n • T.d
  have hη : Function.Injective (fun u ↦ A.act u η) := Weights.free hq reg
  apply T.injective hη
  rw [map_sum,← Virtual.fibre_sum (T.projection η) hμ hη 1 (T.orbit _) x,hx]
  simp

namespace Shifts
variable (T : Shifts P B) (U : Submodule ℂ V)
  (stable : ∀ g, ∀ x ∈ U, ρ g x ∈ U)
  (φ : K →* G) (μ : L) (hφ : Stabilizes A μ φ)

include T hφ in
/-- The result holds on any invariant subspace, including the coherent
families with a specified annihilator variety cutoff. -/
theorem coinvariant_zero {q : L} (reg : Function.Injective fun u ↦ A.act u q)
    (x : U) (hx : P.value μ x.val = 0) :
    Coinvariants.mk ((ρ.subrepresentation U (fun g {_} ↦ stable g _)).comp φ) x = 0 := by
  let σ := ρ.subrepresentation U (fun g {_} ↦ stable g _)
  let π := Coinvariants.mk (σ.comp φ)
  let J := Finset.univ.filter fun u ↦ A.act u μ = A.act (1 : G) μ
  have hj : J.Nonempty := ⟨1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  have hn : (J.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hj).ne'
  have ht : (∑ g ∈ J, σ g x) = 0 := by
    apply U.subtype_injective
    rw [map_sum,map_zero]
    exact T.sum_zero reg μ x.val hx
  have he (g) (hg : g ∈ J) : π (σ g x) = π x := by
    have ha := (Finset.mem_filter.mp hg).2
    rw [A.one] at ha
    obtain ⟨k,rfl⟩ := (hφ g).mp ha
    exact Coinvariants.mk_self_apply (σ.comp φ) k x
  have hz := congrArg π ht
  rw [map_sum,Finset.sum_congr rfl he,Finset.sum_const,map_zero] at hz
  have hm : (J.card : ℂ) • π x = 0 := by rwa [Nat.cast_smul_eq_nsmul]
  exact (smul_eq_zero.mp hm).resolve_left hn

end Shifts

namespace Coefficients
variable {𝔤 R I : Type} [AddCommGroup 𝔤] [Module ℂ 𝔤] [Ring R] [Algebra ℂ R]
  {D : PBW 𝔤 R} (M : Coefficients D P I) (S : Set (Dual ℂ 𝔤))

/-- The actual subrepresentation on all coherent families satisfying the cutoff. -/
def retained : Representation ℂ G (M.cutoff S) :=
  ρ.subrepresentation _ (fun g {_} ↦ M.stable S g _)

/-- The target of singular evaluation, as the intersection of two class spans. -/
def fibre (μ : L) := P.equations.block μ ⊓ M.space S

def evaluate (μ : L) : M.cutoff S →ₗ[ℂ] M.fibre S μ :=
  ((P.value μ).comp (M.cutoff S).subtype).codRestrict _ fun x ↦
    ⟨(P.equiv x.val).prop.1 μ,(mem_families _ _).mp x.prop μ⟩

variable (T : Shifts P B) {q : L} (reg : Function.Injective fun u ↦ A.act u q)
  (μ : L) (φ : K →* G) (hφ : Stabilizes A μ φ)

abbrev quotient (φ : K →* G) := Coinvariants ((M.retained S).comp φ)

def project (φ : K →* G) : M.cutoff S →ₗ[ℂ] M.quotient S φ :=
  Coinvariants.mk _

def trivialMultiplicity (φ : K →* G) :=
  inducedMultiplicity φ 1 (M.retained S)

omit [Fintype G] in
theorem rank [Finite K] [FiniteDimensional ℂ V] :
    finrank ℂ (M.quotient S φ) = M.trivialMultiplicity S φ :=
  coinv_rank (M.retained S) φ

omit [Fintype G] in
include hφ in
theorem fixed (k : K) :
    M.evaluate S μ ∘ₗ (M.retained S).comp φ k = M.evaluate S μ := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change P.value μ (ρ (φ k) x.val) = P.value μ x.val
  rw [Chart.action,← map_inv,(hφ _).mpr ⟨_,rfl⟩]

include T reg hφ in
theorem kernel :
    LinearMap.ker (M.evaluate S μ) = Coinvariants.ker ((M.retained S).comp φ) := by
  apply SetLike.ext
  intro x
  rw [LinearMap.mem_ker,← Coinvariants.mk_eq_zero]
  constructor
  · intro h
    exact T.coinvariant_zero (M.cutoff S) (M.stable S) φ μ hφ reg x (congrArg Subtype.val h)
  intro h
  rw [← Coinvariants.lift_mk _ _ (M.fixed S μ φ hφ) x,h,map_zero]

include T reg in
theorem surjective (hd : M.Diagonal T)
    (onto : ∀ y ∈ P.equations.block μ, ∃ x, P.value μ x = y) :
    Function.Surjective (M.evaluate S μ) := by
  intro y
  obtain ⟨x,hx⟩ := onto _ y.prop.1
  have hy : P.value μ x ∈ M.space S := hx.symm ▸ y.prop.2
  obtain ⟨z,hz,hm⟩ := T.average (M.space S) (M.tensor_stable S)
    (M.projection_stable S T hd) reg μ x hy
  exact ⟨⟨z,hm⟩,Subtype.ext (hz.trans hx)⟩

/-- The quotient isomorphism of 5.1 follows from the two shifts and
surjectivity of unrestricted evaluation. -/
def descend (T : Shifts P B) {q : L} (reg : Function.Injective fun u ↦ A.act u q)
    (μ : L) (φ : K →* G) (hφ : Stabilizes A μ φ) (hd : M.Diagonal T)
    (onto : ∀ y ∈ P.equations.block μ, ∃ x, P.value μ x = y) :
    Coinvariants ((M.retained S).comp φ) ≃ₗ[ℂ] M.fibre S μ :=
  (Submodule.quotEquivOfEq _ _ (M.kernel S T reg μ φ hφ).symm).trans
    ((M.evaluate S μ).quotKerEquivOfSurjective (M.surjective S T reg μ hd onto))

end Coefficients
end BMSZ.Counting.Continuation.AV
