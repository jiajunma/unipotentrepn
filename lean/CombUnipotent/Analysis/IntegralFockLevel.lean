import CombUnipotent.Analysis.IntegralFockDegree

/-! # The filtration on a quotient of the polynomial oscillator tensor -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock
open Module TensorProduct
open scoped Classical TensorProduct

variable {V W X Y : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {F : Layers V X} {T : Layers W Y}
  {ι : Type*}

variable (F : Layers V X) (q : Pol ι →ₗ[ℂ] X →ₗ[ℂ] Y)

/-- Consecutive Fock degrees 2j and 2j+1 get weight j. -/
def level (n : ℕ) : Submodule ℂ Y :=
  Submodule.span ℂ {y | ∃ (d m : ℕ) (p : Slot ι d) (x : F.space m),
    d/2 + m ≤ n ∧ q p.val x.val = y}

theorem start : level F q 0 = ⊥ := by
  apply eq_bot_iff.mpr
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨d,m,p,x,hm,rfl⟩
  have hm0 : m = 0 := by omega
  subst m
  have hx : x.val = 0 := (Submodule.mem_bot ℂ).mp (show x.val ∈ (⊥ : Submodule ℂ X) by rw [← F.start]; exact x.property)
  rw [hx,map_zero]
  exact Submodule.zero_mem _

theorem mono : Monotone (level F q) := by
  intro n m h
  apply Submodule.span_mono
  rintro _ ⟨d,i,p,x,hi,rfl⟩
  exact ⟨d,i,p,x,hi.trans h,rfl⟩

theorem slot_mem {d m n : ℕ} (p : Slot ι d) (x : F.space m) (h : d/2 + m ≤ n) :
    q p.val x.val ∈ level F q n := Submodule.subset_span ⟨d,m,p,x,h,rfl⟩

theorem mem {m n : ℕ} (p : Pol ι) (x : F.space m) (h : p.totalDegree/2 + m ≤ n) :
    q p x.val ∈ level F q n := by
  rw [← decompose p,map_sum,LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun d hd ↦ slot_mem F q (part d p) x ?_
  have := Finset.mem_range.mp hd
  omega

theorem finite [Finite ι] (hf : ∀ n, FiniteDimensional ℂ (F.space n)) (n : ℕ) :
    FiniteDimensional ℂ (level F q n) := by
  let A := MvPolynomial.restrictTotalDegree ι ℂ (2*n+1)
  let U : A →ₗ[ℂ] F.space n →ₗ[ℂ] Y := (q.comp A.subtype).compl₂ (F.space n).subtype
  let S := (TensorProduct.lift U).range
  have : FiniteDimensional ℂ S := Module.Finite.of_fg (Submodule.fg_range _)
  apply Submodule.finiteDimensional_of_le (S₂ := S)
  apply Submodule.span_le.mpr
  rintro _ ⟨d,m,p,x,h,rfl⟩
  have hp : p.val ∈ A := (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr
    ((slot_degree p).trans (by omega))
  exact ⟨(⟨p.val,hp⟩ : A) ⊗ₜ[ℂ] (⟨x.val,F.mono (by omega : m ≤ n) x.property⟩ : F.space n),rfl⟩

/-- The source need only be exhausted on the algebraic vectors entering the quotient. -/
theorem exhaustive
    (hq : Submodule.span ℂ {y | ∃ (p : Pol ι) (m : ℕ) (x : F.space m), q p x.val = y} = ⊤)
    (y : Y) : ∃ n, y ∈ level F q n := by
  have hy : y ∈ Submodule.span ℂ {y | ∃ (p : Pol ι) (m : ℕ) (x : F.space m), q p x.val = y} := hq.symm ▸
    Submodule.mem_top
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨p,m,x,rfl⟩ := hy
    exact ⟨_,mem F q p x le_rfl⟩
  | zero => exact ⟨0,Submodule.zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨i,hi⟩ := hx
    obtain ⟨j,hj⟩ := hy
    exact ⟨max i j,Submodule.add_mem _ (mono F q (le_max_left _ _) hi)
      (mono F q (le_max_right _ _) hj)⟩
  | smul c x _ hx =>
    obtain ⟨i,hi⟩ := hx
    exact ⟨i,Submodule.smul_mem _ c hi⟩

theorem stable (a : Pol ι → Pol ι)
    (ha : ∀ d (p : Slot ι d), a p.val ∈ Slot ι d)
    (t : Module.End ℂ Y) (ht : ∀ p x, t (q p x) = q (a p) x) (n : ℕ) (y : Y)
    (hy : y ∈ level F q n) : t y ∈ level F q n := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨d,m,p,x,h,rfl⟩ := hy
    rw [ht]
    exact slot_mem F q ⟨_,ha d p⟩ x h
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

end BMSZ.Analysis.SectionTen.Moment.Fock
