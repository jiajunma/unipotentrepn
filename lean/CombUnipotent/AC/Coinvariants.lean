import CombUnipotent.AC.Deck
import CombUnipotent.AC.Joint

/-! # Exactness for polynomial stabilizer actions

The mean is needed only on scalar matrix coefficients of the middle term.
This proof does not assume complete reducibility of the orbit stabilizer.
-/

noncomputable section
namespace BMSZ.AC.Joint
open Module Orbit Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open scoped Classical Fibres

variable {V W G H : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [Group G] [Group H] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V} {s : Cover G Q} {t : Cover H P}
  {xs ys : DualPart}
variable {i : (orbitRanks Q ys).points} {L : Subgroup G}
  {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z]
  {ρ : At s i →* Module.End ℂ X} {σ : At s i →* Module.End ℂ Y}
  {τ : At s i →* Module.End ℂ Z}

open MvPolynomial

theorem scalar_mem (s : Cover G Q) {F : (Coordinate V ⊕ Bool → ℂ) → ℂ}
    (h : Regular.Scalar F) : (fun g ↦ F (Stabilizer.coordinates s g)) ∈ CoverRing.ring s := by
  obtain ⟨p,hp⟩ := h
  simp_rw [← hp]
  clear hp
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [eval_C]
    exact (CoverRing.ring s).algebraMap_mem c
  | add p q h k =>
    simp only [map_add]
    exact (CoverRing.ring s).add_mem h k
  | mul_X p j h =>
    simp only [map_mul,eval_X]
    apply (CoverRing.ring s).mul_mem h
    rw [CoverRing.all_coordinates]
    exact Algebra.subset_adjoin (Set.mem_range_self j)

theorem twist_mem (hp : Stabilizer.Polynomial (Stabilizer.groupAt s (orbitRanks Q ys))
    (Stabilizer.coordinates s) σ) (y : Y) (ℓ : Dual ℂ Y) :
    ∃ f ∈ CoverRing.ring s, ∀ g : At s i, f g.val = ℓ (s.vacuum g.val • σ g y) := by
  obtain ⟨P,hP,he⟩ := hp y
  have h := Regular.Expression.smul (Regular.Scalar.coord (Sum.inr true)) hP
  refine ⟨_,scalar_mem s (h.profile ℓ),fun g ↦ ?_⟩
  rw [he g]
  rfl

theorem diff (L : Subgroup G) (ρ : At s i →* Module.End ℂ X) (g : At s i)
    (hg : g.val ∈ L) (x : X) : s.vacuum g.val • ρ g x - x ∈ diffs s L ρ :=
  Submodule.subset_span ⟨g,hg,x,rfl⟩

theorem diff_map {f : X →ₗ[ℂ] Y} (he : ∀ g x, f (ρ g x) = σ g (f x)) (L : Subgroup G) :
    (diffs s L ρ).map f ≤ diffs s L σ := by
  rw [Submodule.map_le_iff_le_comap]
  apply Submodule.span_le.mpr
  rintro _ ⟨g,hg,x,rfl⟩
  apply Submodule.mem_comap.mpr
  rw [map_sub,map_smul,he]
  exact diff _ _ g hg _

theorem diff_image {f : X →ₗ[ℂ] Y} (he : ∀ g x, f (ρ g x) = σ g (f x))
    (hf : Function.Surjective f) (L : Subgroup G) :
    (diffs s L ρ).map f = diffs s L σ := by
  refine le_antisymm (diff_map he L) (Submodule.span_le.mpr ?_)
  rintro _ ⟨g,hg,y,rfl⟩
  obtain ⟨x,rfl⟩ := hf y
  exact ⟨_,diff L ρ g hg x,by rw [map_sub,map_smul,he]⟩

def coefficient (hl : L ≤ At s i) (σ : At s i →* Module.End ℂ Y) (ℓ : Dual ℂ Y) :
    Y →ₗ[ℂ] (L → ℂ) where
  toFun y k := ℓ (s.vacuum k.val • σ ⟨k.val,hl k.prop⟩ y)
  map_add' y z := by funext k; rw [map_add,smul_add,map_add]; rfl
  map_smul' c y := by
    funext k
    rw [map_smul (σ _),smul_comm,map_smul ℓ]
    rfl

theorem coefficient_product (hl : L ≤ At s i) (σ : At s i →* Module.End ℂ Y)
    (ℓ : Dual ℂ Y) (g : At s i) (hg : g.val ∈ L) (y : Y) (k : L) :
    coefficient hl σ ℓ (s.vacuum g.val • σ g y) k =
      coefficient hl σ ℓ y (k * ⟨g.val,hg⟩) := by
  change ℓ (s.vacuum k.val • σ ⟨k.val,hl k.prop⟩ (s.vacuum g.val • σ g y)) =
    ℓ (s.vacuum (k.val*g.val) • σ (⟨k.val,hl k.prop⟩ * g) y)
  rw [map_smul (σ _),smul_smul,map_mul,map_mul]
  rfl

theorem annihilate (hm : HasMean s L) (hl : L ≤ At s i)
    (hp : Stabilizer.Polynomial (Stabilizer.groupAt s (orbitRanks Q ys))
      (Stabilizer.coordinates s) σ) (ℓ : Dual ℂ Y) :
    ∃ R : Dual ℂ (L → ℂ), (∀ c, R (fun _ ↦ c) = c) ∧
      diffs s L σ ≤ (R.comp (coefficient hl σ ℓ)).ker := by
  obtain ⟨R,hR,hi⟩ := hm
  refine ⟨R,hR,Submodule.span_le.mpr ?_⟩
  rintro _ ⟨g,hg,y,rfl⟩
  obtain ⟨f,hf,he⟩ := twist_mem hp y ℓ
  have eq : coefficient hl σ ℓ y = fun k ↦ f k.val :=
    funext fun k ↦ (he ⟨k.val,hl k.prop⟩).symm
  apply LinearMap.mem_ker.mpr
  rw [map_sub,sub_eq_zero,LinearMap.comp_apply,LinearMap.comp_apply]
  rw [funext (coefficient_product hl σ ℓ g hg y),eq]
  exact hi f hf ⟨g.val,hg⟩

theorem diff_preimage (hm : HasMean s L) (hl : L ≤ At s i)
    (hp : Stabilizer.Polynomial (Stabilizer.groupAt s (orbitRanks Q ys))
      (Stabilizer.coordinates s) σ)
    {j : X →ₗ[ℂ] Y} (hj : Function.Injective j) (he : ∀ g x, j (ρ g x) = σ g (j x)) :
    (diffs s L σ).comap j = diffs s L ρ := by
  refine le_antisymm ?_ (Submodule.map_le_iff_le_comap.mp (diff_map he L))
  intro x hx
  apply (Submodule.Quotient.mk_eq_zero _).mp
  apply Fock.dual_ext
  intro ℓ
  obtain ⟨p,hp'⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hj)
  let D := diffs s L ρ
  let α := (ℓ.comp D.mkQ).comp p
  obtain ⟨R,hR,hk⟩ := annihilate hm hl hp α
  have eq : coefficient hl σ α (j x) = fun _ ↦ ℓ (D.mkQ x) := by
    funext k
    let g : At s i := ⟨_,hl k.prop⟩
    change ℓ (D.mkQ (p (s.vacuum g.val • σ g (j x)))) = ℓ (D.mkQ x)
    have hh (y) : p (j y) = y := DFunLike.congr_fun hp' y
    rw [← he,← map_smul,hh]
    exact congrArg ℓ ((Submodule.Quotient.eq D).mpr (diff L ρ g k.prop x))
  have hz := LinearMap.mem_ker.mp (hk (Submodule.mem_comap.mp hx))
  rw [LinearMap.comp_apply,eq,hR] at hz
  rw [map_zero]
  exact hz

end BMSZ.AC.Joint
