import CombUnipotent.AC.FiniteSupport
import CombUnipotent.AC.GradedTruncation

/-! # Controlled polynomial spans of finitely many symbol vectors -/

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

open MvPolynomial AV.NormalImages

variable {r q : ℕ} (l : Fin r → Coordinate V) (w : Fin q → F.Gr)

def applyTo (v : F.Gr) : MvPolynomial (Fin r) ℂ →ₗ[ℂ] F.Gr where
  toFun p := rename l p • v
  map_add' p t := by rw [map_add,add_smul]
  map_smul' c p := by rw [map_smul,smul_assoc]; rfl

def generated (n : ℕ) : Submodule ℂ F.Gr :=
  ⨆ j, pieces (applyTo l (w j)) n

theorem generated_mono : Monotone (generated l w) := by
  intro m n h
  apply iSup_mono
  intro j
  apply Submodule.span_mono
  rintro v ⟨a,ha,hv⟩
  exact ⟨a,ha.trans h,hv⟩

theorem generators_mem (n : ℕ) (j : Fin q) : w j ∈ generated l w n := by
  refine Submodule.mem_iSup_of_mem j (Submodule.subset_span ?_)
  refine ⟨0,by rw [map_zero]; exact Nat.zero_le _,?_⟩
  change rename l (1 : MvPolynomial (Fin r) ℂ) • w j = _
  rw [map_one,one_smul]

theorem raises_variable (i : Fin r) {n : ℕ} {v : F.Gr} (h : v ∈ generated l w n) :
    (MvPolynomial.X (l i) : Poly V) • v ∈ generated l w (n+1) := by
  refine Submodule.iSup_induction _ (motive := fun z ↦
    (MvPolynomial.X (l i) : Poly V) • z ∈ generated l w (n+1)) h ?_ (by rw [smul_zero]; exact Submodule.zero_mem _)
    (fun a b ha hb ↦ by rw [smul_add]; exact Submodule.add_mem _ ha hb)
  intro j x hx
  induction hx using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨m,hm,rfl⟩ := ha
    refine Submodule.mem_iSup_of_mem j (Submodule.subset_span ?_)
    refine ⟨Finsupp.single i 1 + m,?_,?_⟩
    · rw [map_add,Finsupp.degree_single,add_comm]
      exact Nat.succ_le_succ hm
    change rename l (monomial (Finsupp.single i 1 + m) (1:ℂ)) • w j =
      (MvPolynomial.X (l i) : Poly V) • rename l (monomial m (1:ℂ)) • w j
    rw [← mul_smul,← rename_X,← map_mul]
    change _ = rename l (monomial (Finsupp.single i 1) (1:ℂ) * monomial m 1) • w j
    rw [monomial_mul_monomial,one_mul]
  | zero => rw [smul_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [smul_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha =>
    rw [smul_comm]
    exact Submodule.smul_mem _ c ha

variable [FiniteDimensional ℂ V]

theorem raises (b : Basis (Fin r) ℂ Q.p) (hl : ∀ i, (l i).comp Q.p.subtype = b.coord i)
    (ha : ∀ u, F.act u = M.D (HC.direction Q u)) (u : Coordinate V)
    {n : ℕ} {v : F.Gr} (h : v ∈ generated l w n) :
    (MvPolynomial.X u : Poly V) • v ∈ generated l w (n+1) := by
  rw [expands b l hl ha]
  simp only [expansion,map_sum,map_mul,rename_X,rename_C]
  simp only [Finset.sum_smul,mul_smul,← algebraMap_eq,IsScalarTower.algebraMap_smul]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (raises_variable l w i h)

end BMSZ.AC.Growth
