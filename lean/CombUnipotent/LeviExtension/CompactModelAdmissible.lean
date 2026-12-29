import CombUnipotent.Theory.WavefrontColumnPointwise
import CombUnipotent.LeviExtension.CompactModelRestriction

/-! # Compact admissibility of restrictions on normalized sections -/

noncomputable section
namespace BMSZ.Theory.LeviExtension

open InducedUnitary SmoothInduction MeasureTheory
open scoped Classical

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G]
  {Q K : Subgroup G} [MeasurableSpace K] {dk : Measure K}
  {D : Decomposition Q dk} {X : Action H} {Y : Action G}
  {S : Sections D X Y}

open WavefrontRow.Incidence.Germs.Column

/-- The vectors detected by a prescribed finite space of compact
matrix coefficients. -/
def profileSpace (K : Subgroup G) (Y : Action G) (W : Submodule ℂ (K → ℂ)) :
    Submodule ℂ Y.V where
  carrier := {y | ∀ l : Y.V →L[ℂ] ℂ, (fun k : K ↦ l (Y.act k y)) ∈ W}
  zero_mem' := by
    intro l
    simp only [map_zero]
    exact W.zero_mem
  add_mem' := by
    intro x y hx hy l
    simp only [map_add]
    exact W.add_mem (hx l) (hy l)
  smul_mem' := by
    intro c x hx l
    simp only [map_smul]
    exact W.smul_mem c (hx l)

omit [TopologicalSpace G] [MeasurableSpace K] in
/-- Restriction, evaluation and sampling suffice for the upper
multiplicity bound. No onto statement is needed. -/
theorem admissible_of_compact_evaluation [SeparatingDual ℂ X.V]
    {L : Subgroup H} (hx : Admissible L X)
    (e : K → Y.V →L[ℂ] X.V)
    (ht : ∀ (k : K) y, e 1 (Y.act k y) = e k y)
    (hs : ∀ y, (∀ k, e k y = 0) → y = 0)
    (i : L → K) (χ : L → ℂ)
    (hu : ∀ (l : L) k y, X.act l (e k y) = χ l • e (i l * k) y) :
    Admissible K Y := by
  intro W hW
  let Z := profileSpace K Y W
  have hw (y : Z) (p : X.V →L[ℂ] ℂ) : (fun k ↦ p (e k y.val)) ∈ W := by
    have h : (fun k : K ↦ p (e 1 (Y.act k y.val))) ∈ W := y.prop (p.comp (e 1))
    simpa only [ht] using h
  obtain ⟨J,hJ,s,v,_,hv⟩ := interpolate
    (fun k : K ↦ (LinearMap.proj k : (K → ℂ) →ₗ[ℂ] ℂ)) (fun _ h ↦ funext h) W
  let R (k : K) : (K → ℂ) →ₗ[ℂ] (L → ℂ) :=
    LinearMap.pi fun l ↦ χ l • LinearMap.proj (i l*k)
  choose P hp he using fun j ↦ hx (W.map (R (s j))) (Module.Finite.map _ _)
  have hval (y : Z) (j : J) : e (s j) y.val ∈ P j := by
    apply he j
    intro p
    refine ⟨_,hw y p,?_⟩
    funext l
    change χ l • p (e (i l*s j) y.val) = p (X.act l (e (s j) y.val))
    rw [hu,map_smul]
  let u : Z →ₗ[ℂ] (∀ j, P j) := LinearMap.pi fun j ↦
    ((e (s j)).toLinearMap.comp Z.subtype).codRestrict _ (fun y ↦ hval y j)
  refine ⟨Z,FiniteDimensional.of_injective u ?_,fun _ h ↦ h⟩
  apply (injective_iff_map_eq_zero u).mpr
  intro y hy
  have h0 (j : J) : e (s j) y.val = 0 := congrArg Subtype.val (congrFun hy j)
  apply Subtype.ext
  apply hs
  intro k
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro p
  rw [map_zero]
  have h := hv _ (hw y p)
  have h' : (fun k ↦ p (e k y.val)) = 0 := by
    rw [h]
    apply Finset.sum_eq_zero
    intro j _
    simp only [LinearMap.proj_apply,h0,map_zero,zero_smul]
  exact congrFun h' k

end BMSZ.Theory.LeviExtension
