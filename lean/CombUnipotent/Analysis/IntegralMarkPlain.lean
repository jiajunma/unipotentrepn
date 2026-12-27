import CombUnipotent.Analysis.IntegralMarkExists

/-! # Partners fixing the deleted subspace pointwise -/

noncomputable section
namespace BMSZ.ClassicalSpace.PolarOrbit
open Module LinearMap BMSZ.Orbit

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {C : ClassicalSpace V} {D : ClassicalSpace W} {f : V →ₗ[ℂ] W}
  {g : V ≃ₗ[ℂ] V} {h : W ≃ₗ[ℂ] W} {e : Module.End ℂ V}

variable {H G : Type*} [Group H] [Group G]
  {s : Cover G D} {t : Cover H C} {i : G} {k : H}

omit [FiniteDimensional ℂ W] in
theorem ker_adjoint (C : ClassicalSpace V) (D : ClassicalSpace W) (f : V →ₗ[ℂ] W) :
    ker (C.bilAdjoint D f) = D.B.orthogonal (range f) := by
  ext y
  rw [mem_ker,BilinForm.mem_orthogonal_iff]
  constructor
  · rintro h _ ⟨x,rfl⟩
    rw [← C.bilAdjoint_spec,h,map_zero]
  · intro h
    exact C.nondegenerate.2 _ fun x ↦ by rw [C.bilAdjoint_spec]; exact h _ ⟨x,rfl⟩

def Plain (C : ClassicalSpace V) (D : ClassicalSpace W) (f : V →ₗ[ℂ] W) (h : W ≃ₗ[ℂ] W) :=
  ∀ y ∈ ker (C.bilAdjoint D f), h y = y

theorem Plain.det (h₀ : Plain C D f h) (a : ℂ) : detOn h (removed C D f a) = 1 :=
  detOn_id fun _ hy ↦ h₀ _ hy.2

namespace Cover.Matches

variable (m : s.Matches t f i k)
include m

theorem plain_partner (hd : C.IsHoweDual D) (hf : f ∈ C.polarization D)
    (hk : ker f = ker (C.momentLeft D f)) :
    ∃ j, s.Matches t f j k ∧ Plain C D f (s.rep j) := by
  have hc := C.isCompl_range_ker_bilAdjoint D f hk
  rw [ker_adjoint] at hc
  obtain ⟨u,hu,hl,hr⟩ := extend_block
    (fun x (hx : x ∈ range f) ↦ C.grading_mem_range D f hd hf hx)
    hc (s.rep i).toLinearMap m.stable_range
    (fun x _ ↦ m.source_rows.grade x) (fun x _ y _ ↦ (s.compact i).1 x y)
  obtain ⟨j,rfl⟩ := s.onto u hu
  refine ⟨j,fun x ↦ (hl (f x) ⟨x,rfl⟩).trans (m x),?_⟩
  rwa [Plain,ker_adjoint]

theorem pure_shift (hd : C.IsHoweDual D) (hf : f ∈ C.polarization D)
    (hk : ker f = ker (C.momentLeft D f)) (hp : Plain C D f (s.rep i))
    (n : ℕ) (a : ℂ) :
    row D (C.momentRight D f) (s.rep i) n a =
      row C (C.momentLeft D f) (t.rep k) (n+1) a := by
  simp only [m.row_shift hd hf hk,hp.det,ite_self,mul_one]

theorem pure_probe (hd : C.IsHoweDual D) (hf : f ∈ C.polarization D)
    (hk : ker f = ker (C.momentLeft D f)) (hp : Plain C D f (s.rep i))
    {n : ℕ} {a : ℂ} (q : Probe C (C.momentLeft D f) (t.rep k) (n+1) a) :
    Probe D (C.momentRight D f) (s.rep i) n a := by
  refine ⟨m.source_rows,q.sign,fun j b ↦ ?_⟩
  simp only [m.pure_shift hd hf hk hp,q.test,Nat.succ.injEq]

theorem pure_first (hd : C.IsHoweDual D) (hf : f ∈ C.polarization D)
    (hk : ker f = ker (C.momentLeft D f)) (hp : Plain C D f (s.rep i))
    {a : ℂ} (q : Probe C (C.momentLeft D f) (t.rep k) 0 a) :
    ∀ n b, row D (C.momentRight D f) (s.rep i) n b = 1 := by
  intro n b
  simp [m.pure_shift hd hf hk hp,q.test]

theorem pure_grade (hd : C.IsHoweDual D) (hf : f ∈ C.polarization D)
    (hk : ker f = ker (C.momentLeft D f)) (hp : Plain C D f (s.rep i))
    (hn : IsNilpotent (C.momentLeft D f)) {n : ℕ} {a : ℂ}
    (q : Probe C (C.momentLeft D f) (t.rep k) n a) (hm : n % 2 = 0) :
    gradeDet D (s.rep i) 1 = (-1)^(n/2) := by
  rw [m.grade_shift hd hf hk,hp.det,mul_one,
    q.odd_image (C.momentLeft_mem_p D hd f hf) hn hm]

end Cover.Matches

theorem row_id (C : ClassicalSpace V) (e : Module.End ℂ V) (n : ℕ) (a : ℂ) :
    row C e 1 n a = 1 := by
  have h (A : Submodule ℂ V) : detOn (1:V ≃ₗ[ℂ] V) A = 1 := detOn_id (fun _ _ ↦ rfl)
  rw [row,band,band,h,h,div_one]

theorem deleted_rows (hd : C.IsHoweDual D) (hf : f ∈ C.polarization D)
    (hk : ker f = ker (C.momentLeft D f)) (s : Cover G D) (t : Cover H C)
    (l : s.stabilizer f) (n : ℕ) (a : ℂ) :
    row D (C.momentRight D f) (s.rep l.val) n a =
      if n = 0 then detOn (s.rep l.val) (removed C D f a) else 1 := by
  rw [(s.stabilizer_matches t l).row_shift hd hf hk,map_one,row_id,one_mul]

end BMSZ.ClassicalSpace.PolarOrbit
