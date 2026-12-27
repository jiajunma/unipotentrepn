import CombUnipotent.Analysis.IntegralTenNoetherian

/-! # The symbol submodule of a closed subrepresentation -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

universe u
namespace InductionStep
open BMSZ.Analysis.Positive
open scoped ComplexConjugate

variable {G : Type*} [Group G] {X : Type*} [AddCommGroup X] [Module ℂ X]
  {V J : Type*} [AddCommGroup V] [Module ℂ V] {F : Layers V X}

def InDegrees (F : Layers V X) (S : Submodule ℂ X) : Submodule ℂ F.sections where
  carrier := {z | ∀ n, z.val n ∈ S}
  zero_mem' _ := S.zero_mem
  add_mem' h k n := S.add_mem (h n) (k n)
  smul_mem' c _ h n := S.smul_mem c (h n)

def firstTerms (F : Layers V X) (S : Submodule ℂ X) : Submodule ℂ F.Gr :=
  (InDegrees F S).map F.lower.mkQ

variable {S T : Submodule ℂ X}

theorem firstTerms_mem {n : ℕ} {x : F.space n} (h : x.val ∈ S) :
    F.term n x ∈ firstTerms F S := by
  refine ⟨F.pureSection n x,?_,rfl⟩
  intro m
  change (if m = n then x.val else 0) ∈ S
  split
  · exact h
  · exact S.zero_mem

theorem firstTerms_le (h : S ≤ T) : firstTerms F S ≤ firstTerms F T :=
  Submodule.map_mono fun _ hz n ↦ h (hz n)

theorem recover (ht : T ≤ S) (h : firstTerms F S ≤ firstTerms F T)
    (n : ℕ) {x : X} (hf : x ∈ F.space n) (hs : x ∈ S) : x ∈ T := by
  induction n generalizing x with
  | zero =>
    rw [F.start,Submodule.mem_bot] at hf
    exact hf.symm ▸ T.zero_mem
  | succ n ih =>
    have hx := h (firstTerms_mem (F := F) (x := ⟨x,hf⟩) hs)
    obtain ⟨z,hz,he⟩ := hx
    have hd : F.pureSection (n+1) ⟨x,hf⟩ - z ∈ F.lower := by
      apply (Submodule.Quotient.mk_eq_zero _).mp
      change F.lower.mkQ (_ - z) = 0
      rw [map_sub,he]
      exact sub_self _
    have hn : x - z.val (n+1) ∈ F.space n := by
      have hh := hd n
      change (if n+1 = n+1 then x else 0) - z.val (n+1) ∈ F.space n at hh
      simpa using hh
    exact (T.sub_mem_iff_left (hz (n+1))).mp (ih hn (S.sub_mem hs (ht (hz (n+1)))))

theorem polynomial_stable (hs : ∀ a x, x ∈ S → F.act a x ∈ S) (p : Poly V) :
    ∀ z ∈ firstTerms F S, p • z ∈ firstTerms F S := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    intro z hz
    rw [← MvPolynomial.algebraMap_eq,IsScalarTower.algebraMap_smul]
    exact (firstTerms F S).smul_mem c hz
  | add p q hp hq =>
    intro z hz
    rw [add_smul]
    exact (firstTerms F S).add_mem (hp z hz) (hq z hz)
  | mul_X p a hp =>
    rintro _ ⟨x,hx,rfl⟩
    rw [mul_smul,F.X_smul,F.symbol_mk]
    apply hp
    refine ⟨F.shift a x,?_,rfl⟩
    rintro (_|n)
    · exact S.zero_mem
    · exact hs _ _ (hx n)

variable [TopologicalSpace X] {t : G →* (X →L[ℂ] X)}
  {K : Type*} [Group K] {i : K →* G} {P : Paths V G J} [Fintype J]
variable [IsTopologicalAddGroup X] [PolynormableSpace ℂ X]
  (h : Layers.Good P i t F) (M : Invariant t)

include h in
theorem stable_degree (a : Coordinate V) (x : X) (hx : x ∈ M.val) :
    F.act a x ∈ M.val := by
  obtain ⟨d,hd⟩ := h.differential
  rw [← hd,Differential.act_apply]
  have := separating_quotient M.prop.1
  refine M.val.sum_mem fun j _ ↦ M.val.smul_mem _ ?_
  apply (Submodule.Quotient.mk_eq_zero M.val).mp
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  have he (u : ℝ) : (L.comp M.val.mkQL) (t (P.line j u) x) = 0 := by
    have hv : M.val.mkQL (t (P.line j u) x) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (M.prop.2 _ _ hx)
    exact (congrArg L hv).trans (map_zero L)
  have ht := d.deriv j x (L.comp M.val.mkQL)
  simp only [he] at ht
  rw [map_zero]
  exact ht.unique (hasDerivAt_const _ _)

def graded (h : Layers.Good P i t F) (M : Invariant t) : Submodule (Poly V) F.Gr where
  toAddSubmonoid := (firstTerms F M.val).toAddSubmonoid
  smul_mem' := fun p z hz ↦ polynomial_stable (stable_degree h M) p z hz

end InductionStep

end BMSZ.Analysis.SectionTen
