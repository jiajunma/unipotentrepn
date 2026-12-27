import CombUnipotent.Analysis.IntegralGradedQuotient

/-! # Graded modules of a finite direct sum -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment
open Module
open scoped Classical

variable {V X Y : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
namespace Layers
variable {I : Type*} {X : I → Type*}
  [∀ i, AddCommGroup (X i)] [∀ i, Module ℂ (X i)]
  (F : ∀ i, Layers V (X i))

def product : Layers V (∀ i, X i) where
  space n := Submodule.pi Set.univ (fun i ↦ (F i).space n)
  start := by
    rw [eq_bot_iff]
    intro x hx
    apply (Submodule.mem_bot _).mpr
    funext i
    have h : x i ∈ (F i).space 0 := hx i trivial
    rwa [(F i).start,Submodule.mem_bot] at h
  mono _ _ h _ hx i hi := (F i).mono h (hx i hi)
  act a := LinearMap.pi (fun i ↦ ((F i).act a).comp (LinearMap.proj i))
  step a n x hx i hi := (F i).step a n (x i) (hx i hi)
  bracket a b n x hx i hi := (F i).bracket a b n (x i) (hx i hi)

@[simp] theorem mem_product (x : ∀ i, X i) (n : ℕ) :
    x ∈ (product F).space n ↔ ∀ i, x i ∈ (F i).space n :=
  ⟨fun h i ↦ h i trivial,fun h i _ ↦ h i⟩

theorem projection (i : I) : Maps (product F) (F i) (LinearMap.proj i) :=
  ⟨fun n x hx ↦ (mem_product F x n).mp hx i,fun _ _ ↦ rfl⟩

def split : (product F).Gr →ₗ[Poly V] (∀ i, (F i).Gr) :=
  LinearMap.pi fun i ↦ (projection F i).induced

theorem split_injective : Function.Injective (split F) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨x,rfl⟩ := (product F).lower.mkQ_surjective z
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  intro n
  apply (mem_product F _ n).mpr
  intro i
  have ht : (F i).lower.mkQ ((projection F i).sections x) = 0 := congrFun hz i
  exact (Submodule.Quotient.mk_eq_zero _).mp ht n

variable [Finite I]

theorem split_surjective : Function.Surjective (split F) := by
  intro y
  choose x hx using fun i ↦ (F i).lower.mkQ_surjective (y i)
  choose N hN using fun i ↦ (x i).prop.2
  obtain ⟨m,hm⟩ := (Set.finite_range N).bddAbove
  let z : (product F).sections := ⟨fun n i ↦ (x i).val n,by
    exact ⟨fun n ↦ (mem_product F _ n).mpr fun i ↦ (x i).prop.1 n,
      m,fun n hn ↦ funext fun i ↦ hN i n ((hm (Set.mem_range_self i)).trans hn)⟩⟩
  exact ⟨(product F).lower.mkQ z,funext hx⟩

def splitEquiv : (product F).Gr ≃ₗ[Poly V] (∀ i, (F i).Gr) :=
  LinearEquiv.ofBijective _ ⟨split_injective F,split_surjective F⟩

theorem product_finite [∀ i, Module.Finite (Poly V) (F i).Gr] :
    Module.Finite (Poly V) (product F).Gr :=
  Module.Finite.of_surjective _ (splitEquiv F).symm.surjective

omit [Finite I] in
theorem product_cutOff {r : ℕ} (h : ∀ i, CutOff V r (F i).Gr) :
    CutOff V r (product F).Gr := by
  intro P hP
  apply Module.mem_annihilator.mpr
  intro x
  apply split_injective F
  rw [map_smul,map_zero]
  exact funext fun i ↦ Module.mem_annihilator.mp (h i P hP) (split F x i)

end Layers

end BMSZ.Analysis.SectionTen.Moment
