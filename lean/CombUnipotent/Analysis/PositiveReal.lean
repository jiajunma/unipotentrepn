import CombUnipotent.Analysis.PositiveRallis
import CombUnipotent.Analysis.LiftGrowth

/-!
# The Hermitian realization of a continuous bilinear pairing

The bilinear pairing is evaluated on the second variable of the Hermitian
form and the conjugate of its first variable. Density identifies the
bilinear left kernel with the *right* kernel of the Hermitian realization.
Positivity then identifies this with its left kernel.
-/

noncomputable section
namespace BMSZ.Analysis.Positive
open scoped ComplexConjugate

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  {B : Pairing E F} {J : E →L⋆[ℂ] F}

/-- The convention is conjugate linear in the first variable. -/
def realize (B : Pairing E F) (J : E →L⋆[ℂ] F) : Form E :=
  B.flip.comp J.toLinearMap

@[simp] theorem realize_apply (x y : E) : realize B J x y = B y (J x) := rfl

theorem realize_continuous (hc : Continuous (fun z : E × F ↦ B z.1 z.2))
    (J : E →L⋆[ℂ] F) : Continuous (fun z : E × E ↦ realize B J z.1 z.2) :=
  hc.comp (continuous_snd.prodMk (J.continuous.comp continuous_fst))

/-- Density is required in the topology on the actual second tensor space. -/
theorem realize_flip_ker (hc : Continuous (fun z : E × F ↦ B z.1 z.2)) (hd : DenseRange J) :
    (realize B J).flip.ker = B.ker := by
  ext y
  rw [LinearMap.mem_ker,LinearMap.mem_ker]
  constructor
  · intro h
    apply LinearMap.ext
    intro z
    refine hd.induction_on (p := fun z ↦ B y z = (0 : F →ₗ[ℂ] ℂ) z) z
      (isClosed_eq (hc.comp (continuous_const.prodMk continuous_id)) continuous_const) ?_
    exact fun x ↦ congrArg (fun f : E →ₗ⋆[ℂ] ℂ ↦ f x) h
  · intro h
    apply LinearMap.ext
    intro x
    exact congrArg (fun f : F →ₗ[ℂ] ℂ ↦ f (J x)) h

theorem realize_ker (hc : Continuous (fun z : E × F ↦ B z.1 z.2)) (hd : DenseRange J)
    (hp : ∀ x, Nonnegative (realize B J x x)) : (realize B J).ker = B.ker := by
  rw [← realize_flip_ker hc hd]
  refine le_antisymm (ker_flip hp) ?_
  intro y hy
  apply (null_iff hp y).mp
  have h : realize B J y y = 0 :=
    congrArg (fun f : E →ₗ⋆[ℂ] ℂ ↦ f y) (LinearMap.mem_ker.mp hy)
  rw [h,Complex.zero_re]

theorem null_realize_iff (hc : Continuous (fun z : E × F ↦ B z.1 z.2)) (hd : DenseRange J)
    (hp : ∀ x, Nonnegative (realize B J x x)) (x : E) :
    (B x (J x)).re = 0 ↔ x ∈ B.ker := by
  rw [← realize_ker hc hd hp]
  exact null_iff hp x

/-- The form lives on the original bilinear left-kernel quotient. -/
def onBilinearQuotient (hc : Continuous (fun z : E × F ↦ B z.1 z.2)) (hd : DenseRange J)
    (hp : ∀ x, Nonnegative (realize B J x x)) : Form (E ⧸ B.ker) :=
  (realize B J).liftQ₂ B.ker B.ker (realize_ker hc hd hp).ge (realize_flip_ker hc hd).ge

@[simp] theorem onBilinearQuotient_mk (hc : Continuous (fun z : E × F ↦ B z.1 z.2))
    (hd : DenseRange J) (hp : ∀ x, Nonnegative (realize B J x x)) (x y : E) :
    onBilinearQuotient hc hd hp (B.ker.mkQ x) (B.ker.mkQ y) = B y (J x) := rfl

/-- A genuine inner product core without replacing the smooth topology. -/
@[instance_reducible]
def bilinearCore (hc : Continuous (fun z : E × F ↦ B z.1 z.2)) (hd : DenseRange J)
    (hp : ∀ x, Nonnegative (realize B J x x)) : InnerProductSpace.Core ℂ (E ⧸ B.ker) where
  toCore := preInner (A := onBilinearQuotient hc hd hp) (by
    intro z
    obtain ⟨x,rfl⟩ := B.ker.mkQ_surjective z
    exact hp x)
  definite z := by
    obtain ⟨x,rfl⟩ := B.ker.mkQ_surjective z
    change B x (J x) = 0 → Submodule.Quotient.mk x = 0
    rw [Submodule.Quotient.mk_eq_zero,← null_realize_iff hc hd hp x]
    exact fun h ↦ by simp [h]

/-- Invariance on representatives suffices in the quotient topology. -/
theorem unitary_on_bilinear {H : Type*} [ContinuousAdd E]
    (hc : Continuous (fun z : E × F ↦ B z.1 z.2)) (hd : DenseRange J)
    (hp : ∀ x, Nonnegative (realize B J x x))
    (T : H → E → E) (S : H → (E ⧸ B.ker) → (E ⧸ B.ker))
    (hi : ∀ h x y, B (T h y) (J (T h x)) = B y (J x))
    (hq : ∀ h x, S h (B.ker.mkQ x) = B.ker.mkQ (T h x)) :
    UnitaryForm S (onBilinearQuotient hc hd hp) where
  continuous := by
    have h := B.ker.isOpenQuotientMap_mkQ
    apply (h.prodMap h).continuous_comp_iff.mp
    exact realize_continuous hc J
  hermitian x y := by
    obtain ⟨a,rfl⟩ := B.ker.mkQ_surjective x
    obtain ⟨b,rfl⟩ := B.ker.mkQ_surjective y
    exact hermitian hp a b
  positive x hx := by
    obtain ⟨y,rfl⟩ := B.ker.mkQ_surjective x
    refine lt_of_le_of_ne (hp y).1 ?_
    exact fun h ↦ hx ((Submodule.Quotient.mk_eq_zero B.ker).mpr
      ((null_realize_iff hc hd hp y).mp h.symm))
  invariant h x y := by
    obtain ⟨a,rfl⟩ := B.ker.mkQ_surjective x
    obtain ⟨b,rfl⟩ := B.ker.mkQ_surjective y
    rw [hq,hq]
    exact hi h a b

end BMSZ.Analysis.Positive
