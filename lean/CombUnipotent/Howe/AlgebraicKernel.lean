import CombUnipotent.Howe.AlgebraicCompression

/-!
# The kernel at an algebraic column

If an input vanishes at the fixed polynomial vector, equivariance
propagates that equality to the left column. Simplicity converts this
to an equality on the compact compression of the input.
-/

noncomputable section
namespace BMSZ.AC.Model.AlgebraicJoint
open Module Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped TensorProduct

variable {V W X G H ι : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [Group G] [Group H] [Fintype ι]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V}
  {s : Cover G Q} {t : Cover H P}
  [Algebra (Poly V) (Pol ι)] [Algebra (Poly W) (Pol ι)]
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}
  {a : G → Pol ι → Pol ι} {b : TargetMove (Poly V) (Poly W) H a}
  {Y U Z' : Type} [AddCommGroup Y] [Module ℂ Y] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z'] [Module ℂ Z']

variable {Z : Model s t α β b} {M : HC s X} {N : HC t Y} {R : HC s U} {T : HC t Z'}
  {L : Submodule ℂ (Pol ι)} (C : Z.AlgebraicColumn L)
  (f : Z.AlgebraicJoint M N)

theorem propagate (g : Z.AlgebraicJoint R N) (hf : L ≤ f.val.ker) (hg : L ≤ g.val.ker)
    {x : X} {u : U} (he : f.val C.v x = g.val C.v u) (p : Pol ι) :
    f.val (C.left p) x = g.val (C.left p) u := by
  let W := (f.val.flip x).eqLocus (g.val.flip u)
  have ht : Z.ByTarget W := by
    constructor
    · intro k q hq
      change f.val q x = g.val q u at hq
      change f.val (b.move k q) x = g.val (b.move k q) u
      rw [f.laws.target,g.laws.target,hq]
    intro B q hq
    change f.val q x = g.val q u at hq
    change f.val (Z.omegaLeft B q) x = g.val (Z.omegaLeft B q) u
    rw [f.laws.targetLie,g.laws.targetLie,hq]
  have hi : L ≤ W := by
    intro q hq
    change f.val q x = g.val q u
    rw [LinearMap.mem_ker.mp (hf hq),LinearMap.mem_ker.mp (hg hq)]
    rfl
  exact C.byTarget W ht hi he p

theorem same_input (g : Z.AlgebraicJoint M T)
    (hm : M.Irreducible) (hg : g ≠ 0) (hl : L ≤ g.val.ker)
    {x : X} (hx : f.val C.v x ≠ 0) : g.val C.v x ≠ 0 := by
  obtain ⟨e,he⟩ := C.sourceTest X M
  intro h
  have hz : e x = 0 := by
    apply g.separates hm hg
    intro p
    have hh := g.propagate C g hl hl (x := x) (u := 0) (by rw [h,map_zero]) p
    rw [map_zero,g.on_source (C := C) he] at hh
    exact hh
  have hk := f.on_source (C := C) he C.v x
  rw [C.left_fixed,hz,map_zero] at hk
  exact hx hk

theorem survives (g : Z.AlgebraicJoint M T)
    (D : Z.AlgebraicColumn (f.val.ker ⊓ g.val.ker))
    (hm : M.Irreducible) (hf : f ≠ 0) :
    ∃ x, f.val D.v x ≠ 0 := by
  by_contra! h
  have he : f.val D.v = 0 := LinearMap.ext h
  apply D.survives
  refine ⟨he,LinearMap.ext fun x ↦ ?_⟩
  by_contra hx
  exact g.same_input D f hm hf inf_le_left hx (h x)

end BMSZ.AC.Model.AlgebraicJoint
