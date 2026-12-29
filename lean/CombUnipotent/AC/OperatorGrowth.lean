import CombUnipotent.AC.GrowthInputs
import CombUnipotent.Annihilator.ActualProjection
import CombUnipotent.Annihilator.Growth

/-! # Bounding the truncated quotient by linear maps between two layers -/

noncomputable section
namespace BMSZ.AC.Growth
open Module Analysis.SectionTen.Moment Orbit Orbit.Levi BMSZ.Theory.Annihilator
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Counting.Continuation
open scoped Classical
open BMSZ.Theory.MixedBound Symbols Fock

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
  {X : Type} [AddCommGroup X] [Module ℂ X] {M : HC s X} {F : Layers V X}

variable [FiniteDimensional ℂ V]

variable (hF : Good F M.K) (ha : ∀ u, F.act u = M.D (HC.direction Q u))
include hF ha

theorem acts (k m : ℕ) {u : algebra Q} (hu : u ∈ (pbw Q).V ^ k) :
    ∀ y ∈ F.space m, atVector M y u ∈ F.space (m+k) := by
  intro y hy
  cases m with
  | zero =>
    rw [F.start,Submodule.mem_bot] at hy
    change M.fibre.d u y ∈ _
    rw [hy]
    exact (show M.fibre.d u 0 = 0 from map_zero _).symm ▸ (F.space _).zero_mem
  | succ m =>
    rw [show m+1+k = m+(k+1) by omega]
    exact level_at hF ha hy k _ hu

def operator (hF : Good F M.K) (ha : ∀ u, F.act u = M.D (HC.direction Q u))
    (k m : ℕ) : ↥((pbw Q).V ^ k : Submodule ℂ (algebra Q)) →ₗ[ℂ]
    (F.space m →ₗ[ℂ] F.space (m+k)) where
  toFun u :=
    { toFun := fun y ↦ ⟨atVector M y.val u.val,acts hF ha k m u.prop _ y.prop⟩
      map_add' := fun x y ↦ Subtype.ext (map_add (M.fibre.d u.val) x.val y.val)
      map_smul' := fun c x ↦ Subtype.ext (map_smul (M.fibre.d u.val) c x.val) }
  map_add' u v := LinearMap.ext fun y ↦ Subtype.ext (map_add (atVector M y.val) u.val v.val)
  map_smul' c u := LinearMap.ext fun y ↦ Subtype.ext (map_smul (atVector M y.val) c u.val)

theorem size_bound {a b : ℕ} (hd : detects M F a b) (k : ℕ) :
    size M.fibre.ann (pbw Q).V k ≤
      finrank ℂ (F.space (a*k+b)) * finrank ℂ (F.space (a*k+b+k)) := by
  let f := operator hF ha k (a*k+b)
  let q := (space M.fibre.ann).mkQ.domRestrict ((pbw Q).V ^ k)
  have h : f.ker ≤ q.ker := by
    intro u hu
    refine (Submodule.Quotient.mk_eq_zero _).mpr (hd k u.val u.prop ?_)
    intro y hy
    exact congrArg Subtype.val (LinearMap.congr_fun (LinearMap.mem_ker.mp hu) ⟨y,hy⟩)
  have := Module.Finite.of_fg ((pbw Q).fg.pow k)
  have := hF.finite (a*k+b)
  have := hF.finite (a*k+b+k)
  have h₁ := f.finrank_range_add_finrank_ker
  have h₂ := q.finrank_range_add_finrank_ker
  have h₃ := Submodule.finrank_mono h
  have h₄ := Submodule.finrank_le f.range
  rw [finrank_linearMap] at h₄
  rw [size,Theory.MixedBound.image,← LinearMap.range_domRestrict]
  change finrank ℂ q.range ≤ _
  omega

end BMSZ.AC.Growth
