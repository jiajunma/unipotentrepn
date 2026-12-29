import CombUnipotent.AC.BalancedKernel
import CombUnipotent.AC.PowerKernel
import CombUnipotent.AC.SliceSupport
import CombUnipotent.AC.TopClass

/-! # Application of the slice and top support conditions to every power -/

noncomputable section

namespace BMSZ.AC.Commutative
open Module Orbit Orbit.Levi Analysis.SectionTen.Moment Fock OrbitFibre OrbitFibre.Polarized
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

variable [SMulCommClass (Poly V) (Poly W) (Pol ι)] [IsScalarTower ℂ (Poly V) (Pol ι)]
  [IsScalarTower ℂ (Poly W) (Pol ι)] [SMulCommClass (Poly V) ℂ (Pol ι)]
  {M N : Type} [AddCommGroup M] [Module (Poly V) M] [Module ℂ M] [IsScalarTower ℂ (Poly V) M]
  [AddCommGroup N] [Module (Poly V) N] [Module ℂ N] [IsScalarTower ℂ (Poly V) N]
  {u : G → M →+ M} {v : G → N →+ N}
  (d : Compatible s u) (e : Compatible s v)
  {xs : DualPart} (c : Polarized P Q xs α β)

open TensorProduct

omit [FiniteDimensional ℂ V] in
theorem submodule_slice (hm : Mixed.OnSlice Q M) (U : Submodule (Poly V) M) :
    Mixed.OnSlice Q U := by
  intro p hp
  exact Module.mem_annihilator.mpr fun z ↦ Subtype.ext
    (Module.mem_annihilator.mp (hm p hp) z.val)

omit [FiniteDimensional ℂ V] in
theorem submodule_support (Q : ClassicalSpace V) (U : Submodule (Poly V) M) :
    Symbols.support Q U ⊆ Symbols.support Q M := by
  intro x hx
  refine ⟨hx.1,fun p hp ↦ hx.2 p ?_⟩
  exact Module.mem_annihilator.mpr fun z ↦ Subtype.ext
    (Module.mem_annihilator.mp hp z.val)

variable (hs : ClassicalCover s) (hr : Rational s (compactOp d))
  (he : finrank ℂ V - xs.tail.sum ≤ 1)
  (hm : Mixed.OnSlice Q M) {r : ℕ} (hp : power M (input Q xs) r = ⊥)

include Z hs hr c he hm hp

theorem layer_kernel_power (i : ℕ) {x : Module.End ℂ W} {q : Poly W}
    (hx : x ∈ shape P xs) (hq : RankProduct xs x q)
    (z : Theta (Poly V) (Poly W) a ((preserves d xs).action i))
    (hz : toImage (Poly W) a (preserves d xs) i z = 0) :
    ∃ n : ℕ, q ^ n • z = 0 := by
  refine toImage_power _ _ _ _ q ?_ z hz
  let U := power M (input Q xs) i
  let T := (preserves d xs).powers i
  have hb : power M (sliceIdeal Q (DualPart.momentDescent xs (finrank ℂ V))) r = ⊥ := by
    rw [slice_rank (descent_nonempty c.dual c.regular ⟨x,hx⟩)]
    exact hp
  exact exact_at_good_top Z (d.subspace T) d (f := U.subtype) (fun _ _ ↦ rfl) hs hr
    c.regular he hx hq (submodule_slice hm U)
    ((submodule_support Q U).trans (Symbols.support_of_power hb)) hm U.subtype_injective

theorem layer_kernel_top (i : ℕ) :
    Bundles.TopZero P xs (toImage (Poly W) a (preserves d xs) i).ker := by
  apply Bundles.TopZero.of_kernel_powers
  intro x hx hcol z hz
  have hx' : x ∈ shape P xs := ⟨hx.1,hcol⟩
  obtain ⟨q,hq,hq',_⟩ := rank_open hx'
  exact ⟨q,by rw [hq']; exact one_ne_zero,layer_kernel_power Z d c hs hr he hm hp i hx' hq z hz⟩

end BMSZ.AC.Commutative
