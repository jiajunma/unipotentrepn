import CombUnipotent.AC.Coordinates
import CombUnipotent.Analysis.IntegralPolarQuotient

/-! # An invariant functional on restrictions of matrix coefficients

Use the actual subgroup projection property. The restriction to the subgroup
is a quotient of the right translation representation of the ambient group.
-/

noncomputable section
namespace BMSZ.AC.Joint
open Module Analysis.SectionTen.Moment OrbitFibre ClassicalSpace ClassicalSpace.PolarOrbit
open scoped Classical

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  [FiniteDimensional ℂ V] {Q : ClassicalSpace V} {s : Cover G Q} {L U : Subgroup G}

section Right
variable {K : Type} [Group K] (T : Submodule ℂ (K → ℂ))
  (ht : ∀ g : K, ∀ f ∈ T, (fun h ↦ f (h*g)) ∈ T)

def right : K →* Module.End ℂ T where
  toFun g :=
    { toFun f := ⟨_,ht g f.val f.prop⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  map_one' := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    exact funext fun h ↦ congrArg f.val (mul_one h)
  map_mul' g h := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    exact funext fun k ↦ congrArg f.val (mul_assoc k g h).symm

theorem right_apply (g : K) (f : T) (h : K) : (right T ht g f).val h = f.val (h*g) := rfl

/-- Project to fixed vectors and evaluate there. Extend the functional
linearly to allow evaluation without a separate membership argument. -/
theorem functional (hd : Reductive (right T ht)) (hc : ∀ c : ℂ, (fun _ ↦ c) ∈ T) :
    ∃ R : Dual ℂ (K → ℂ), (∀ c, R (fun _ ↦ c) = c) ∧
      ∀ f ∈ T, ∀ g, R (fun h ↦ f (h*g)) = R f := by
  let ρ := right T ht
  let A := ((LinearMap.proj (1 : K)).comp T.subtype).comp (fixed ρ).subtype
  let B := (A.comp hd.equivalence.symm.toLinearMap).comp (moving ρ).mkQ
  obtain ⟨R,hR⟩ := B.exists_extend (p := T)
  have he (f : T) : R f.val = A (hd.equivalence.symm ((moving ρ).mkQ f)) :=
    DFunLike.congr_fun hR f
  refine ⟨R,fun c ↦ ?_,fun f hf g ↦ ?_⟩
  · let u : T := ⟨_,hc c⟩
    let v : fixed ρ := ⟨u,fun _ ↦ rfl⟩
    change R u.val = c
    rw [he]
    change A (hd.equivalence.symm (hd.equivalence v)) = c
    rw [LinearEquiv.symm_apply_apply]
    rfl
  let u : T := ⟨f,hf⟩
  change R (ρ g u).val = R u.val
  have hm : (moving ρ).mkQ (ρ g u) = (moving ρ).mkQ u :=
    (Submodule.Quotient.eq _).mpr (diff_mem _ g (Submodule.mem_top : u ∈ (⊤ : Submodule ℂ T)))
  rw [he,he,hm]

end Right

open MatrixMap

theorem right_stable (s : Cover G Q) (g : G) (f : G → ℂ) (hf : f ∈ scalarSpace s) :
    (fun h ↦ f (h*g)) ∈ scalarSpace s := by
  have h : MatrixMap s f := hf
  change MatrixMap s (fun h ↦ f (h*g))
  simpa only [mul_inv_rev,inv_inv] using (h.inv.left g⁻¹).inv

theorem translations (s : Cover G Q) : Algebraic s (right (scalarSpace s) (right_stable s)) := by
  intro f
  let T := scalarSpace s
  let I : Module.End ℂ (G → ℂ) :=
    { toFun x g := x g⁻¹
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  obtain ⟨p,hp⟩ := (LinearMap.id : T →ₗ[ℂ] T).exists_extend (p := T)
  have hf : MatrixMap s f.val := f.prop
  have he (g : G) :
      I (fun h ↦ f.val (g⁻¹*h)⁻¹) = (right T (right_stable s) g f).val := by
    funext h
    change f.val (g⁻¹*h⁻¹)⁻¹ = f.val (h*g)
    rw [mul_inv_rev,inv_inv,inv_inv]
  have h := ((hf.inv.translates.inv).post I).post p
  have eq (v : T) : p v.val = v := DFunLike.congr_fun hp v
  simpa only [he,eq] using h

def restrictMatrix (s : Cover G Q) (L : Subgroup G) :
    scalarSpace s →ₗ[ℂ] (L → ℂ) where
  toFun f h := f.val h.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem range_stable (s : Cover G Q) (L : Subgroup G) (g : L) (f : L → ℂ)
    (hf : f ∈ (restrictMatrix s L).range) : (fun h ↦ f (h*g)) ∈ (restrictMatrix s L).range := by
  obtain ⟨u,rfl⟩ := hf
  exact ⟨right (scalarSpace s) (right_stable s) g.val u,rfl⟩

/-- Right-invariant functional for matrix functions restricted to a
projectable subgroup, normalized on constants. -/
theorem matrix_mean (h : Projectable.{0} s L.subtype) :
    ∃ R : Dual ℂ (L → ℂ), (∀ c, R (fun _ ↦ c) = c) ∧
      ∀ f : G → ℂ, MatrixMap s f → ∀ g : L,
        R (fun k ↦ f (k.val*g.val)) = R (fun k ↦ f k.val) := by
  let A := restrictMatrix s L
  have hd : Reductive (right A.range (range_stable s L)) :=
    h.reductive (translations s) A.rangeRestrict A.surjective_rangeRestrict (fun _ _ ↦ rfl)
  obtain ⟨R,hR,he⟩ := functional _ _ hd (fun c ↦ ⟨⟨_,MatrixMap.constant c⟩,rfl⟩)
  exact ⟨R,hR,fun f hf g ↦ he _ ⟨⟨f,hf⟩,rfl⟩ g⟩

end BMSZ.AC.Joint
