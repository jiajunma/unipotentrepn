import CombUnipotent.Howe.AlgebraicKernel

/-!
# Excluding the direct sum of two simple algebraic quotients

The target compression of the joint span is contained in the image
of a single map from the common input. Its two coordinates at that
vector have the same kernel.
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

variable {Z : Model s t α β b} {M : HC s X} {N : HC t Y} {T : HC t Z'}
  (f : Z.AlgebraicJoint M N) (g : Z.AlgebraicJoint M T)

def pairedSpan : Submodule ℂ (Y × Z') :=
  Submodule.span ℂ {z | ∃ p x, (f.val p x,g.val p x) = z}

theorem right_range (C : Z.AlgebraicColumn (f.val.ker ⊓ g.val.ker)) (p : Pol ι) (x : X) :
    (f.val (C.right p) x,g.val (C.right p) x) ∈ ((f.val C.v).prod (g.val C.v)).range := by
  let F := (f.val C.v).prod (g.val C.v)
  let W := ⨅ x, F.range.comap ((f.val.flip x).prod (g.val.flip x))
  have hw (p) : p ∈ W ↔ ∀ x, (f.val p x,g.val p x) ∈ F.range := Submodule.mem_iInf _
  have hi : Z.BySource W := by
    constructor
    · intro k q hq
      refine (hw _).mpr fun x ↦ ?_
      rw [f.laws.source,g.laws.source]
      exact (hw _).mp hq _
    intro A q hq
    refine (hw _).mpr fun x ↦ ?_
    rw [f.laws.sourceLie,g.laws.sourceLie]
    exact F.range.neg_mem ((hw _).mp hq _)
  have hl : f.val.ker ⊓ g.val.ker ≤ W := by
    intro q hq
    refine (hw _).mpr fun x ↦ ?_
    rw [LinearMap.mem_ker.mp hq.1,LinearMap.mem_ker.mp hq.2]
    exact F.range.zero_mem
  have hv : C.v ∈ W := (hw _).mpr (LinearMap.mem_range_self F)
  exact (hw _).mp (C.bySource W hi hl hv p) x

theorem paired_proper (hc : Z.AlgebraicColumns) (hm : M.Irreducible)
    (hf : f ≠ 0) (hg : g ≠ 0) : f.pairedSpan g ≠ ⊤ := by
  obtain ⟨C⟩ := f.column hc hf g
  obtain ⟨x,hx⟩ := f.survives g C hm hf
  obtain ⟨r,hr⟩ := C.targetTest Y N
  obtain ⟨t,ht⟩ := C.targetTest Z' T
  let F := (f.val C.v).prod (g.val C.v)
  have h : f.pairedSpan g ≤ F.range.comap (r.prodMap t) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p,x,rfl⟩
    change (r (f.val p x),t (g.val p x)) ∈ F.range
    rw [← f.on_target (C := C) hr,← g.on_target (C := C) ht]
    exact f.right_range g C p x
  intro e
  have hv : (f.val C.v x,0) ∈ f.pairedSpan g := e.symm ▸ Submodule.mem_top
  have hy : (f.val C.v x,0) ∈ F.range := by
    have he : (r (f.val C.v x),t 0) ∈ F.range := h hv
    rwa [← f.on_target (C := C) hr,C.right_fixed,map_zero] at he
  obtain ⟨y,he⟩ := hy
  have hz : f.val C.v y ≠ 0 := (congrArg Prod.fst he).trans_ne hx
  exact f.same_input C g hm hg inf_le_right hz (congrArg Prod.snd he)

end BMSZ.AC.Model.AlgebraicJoint
