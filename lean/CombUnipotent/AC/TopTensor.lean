import CombUnipotent.AC.TopGraph

/-! # Ambient and independent tensor kernels on the rank open -/

noncomputable section

namespace BMSZ.AC
open Module Orbit Orbit.Levi Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped Classical TensorProduct

variable {V W X G H ι : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [Group G] [Group H] [Fintype ι]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P}
  [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
  (Z : Model s t α β b)

open MvPolynomial Affine ClassicalSpace.MomentTangent
variable {δ : Type} [Fintype δ] (d : Affine.Frame Q δ)

namespace Model

variable {M N : Type} [AddCommGroup M] [Module (Poly V) M]
  [AddCommGroup N] [Module (Poly V) N]

open TensorProduct

/-- Both balancing relations hold. The equivalence preserves every pure tensor. -/
def slice_tensor (Z : Model s t α β b) (hm : Mixed.OnSlice Q M) :
    let := (d.substitution ι).toAlgebra
    let := d.scalar M
    Pol ι ⊗[Poly V] M ≃ₗ[Pol ι] Pol ι ⊗[(MvPolynomial δ ℂ)] M := by
  let := (d.substitution ι).toAlgebra
  let := d.scalar M
  let : SMulCommClass (MvPolynomial δ ℂ) (Poly V) (Pol ι) :=
    ⟨fun r p a ↦ by simp only [Algebra.smul_def]; exact mul_left_comm _ _ _⟩
  let : CompatibleSMul (MvPolynomial δ ℂ) (Poly V) (Pol ι) M := by
    constructor
    intro p a m
    have e : (d.expand p) • a = p • a := by
      rw [Algebra.smul_def,Algebra.smul_def]
      exact congrArg (· * a) (Z.source_restrict d p)
    rw [← e,smul_tmul,d.expand_smul hm]
  let : CompatibleSMul (Poly V) (MvPolynomial δ ℂ) (Pol ι) M := by
    constructor
    intro r a m
    have e : r • a = d.ambient r • a := by
      rw [Algebra.smul_def,Algebra.smul_def]
      have he : d.substitution ι (d.expand (d.ambient r)) =
          algebraMap (Poly V) (Pol ι) (d.ambient r) := Z.source_restrict d _
      rw [d.expand_ambient] at he
      exact congrArg (· * a) he
    rw [e,smul_tmul]
    rfl
  exact equivOfCompatibleSMul (MvPolynomial δ ℂ) (Poly V) (Pol ι) (Pol ι) M

theorem slice_tensor_natural (hm : Mixed.OnSlice Q M) (hn : Mixed.OnSlice Q N)
    (f : M →ₗ[Poly V] N) (w : Pol ι ⊗[Poly V] M) :
    let := (d.substitution ι).toAlgebra
    let := d.scalar M
    let := d.scalar N
    (d.restrictMap f).lTensor (Pol ι) (Z.slice_tensor d hm w) =
      Z.slice_tensor d hn (f.lTensor (Pol ι) w) := by
  let := (d.substitution ι).toAlgebra
  let := d.scalar M
  let := d.scalar N
  dsimp only
  induction w using TensorProduct.inductionOn with
  | tmul => rfl
  | add _ _ hx hy => simp only [map_add,hx,hy]

variable {xs : DualPart} {x : Module.End ℂ W} {q : Poly W}
  (h : DualPart.RegularDescent xs (finrank ℂ V))
  (he : finrank ℂ V - xs.tail.sum ≤ 1)
  (hx : x ∈ shape P xs) (hq : RankProduct xs x q)
  (hm : Mixed.OnSlice Q M)
  (hs : Symbols.support Q M ⊆ shapeClosure Q (DualPart.momentDescent xs (finrank ℂ V)))

include Z d h he hx hq hm hs in
theorem top_ambient_kernel (hn : Mixed.OnSlice Q N)
    (f : M →ₗ[Poly V] N) (hf : Function.Injective f) :
    ∀ w : Pol ι ⊗[Poly V] M, f.lTensor (Pol ι) w = 0 →
      ∃ n : ℕ, (algebraMap (Poly W) (Pol ι) q) ^ n • w = 0 := by
  let := (d.substitution ι).toAlgebra
  let := d.scalar M
  let := d.scalar N
  intro w hw
  have h₀ : d.locus M ⊆ _ := (d.locus_eq hm).le.trans hs
  obtain ⟨n,hn'⟩ := Z.top_tensor_kernel d h he hx hq h₀ (d.restrictMap f) hf
    (Z.slice_tensor d hm w) (by rw [Z.slice_tensor_natural d hm hn,hw,map_zero])
  exact ⟨n,(Z.slice_tensor d hm).injective (by rw [map_smul,map_zero,hn'])⟩

end Model

end BMSZ.AC
