import CombUnipotent.AC.BoundaryCover
import CombUnipotent.AC.CancelTest

/-! # Polynomial relations on principal opens along the entire boundary -/

noncomputable section
namespace BMSZ.AC.Boundary
open Module Counting.Continuation Wall AV
open BMSZ.Theory BMSZ.Theory.MixedBound BMSZ.Theory.Annihilator
open scoped Classical

open Analysis.SectionTen.Moment Orbit Orbit.Levi
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle
open ClassicalSpace.PolarOrbit.Graded ClassicalSpace.PolarOrbit.Infinitesimal
open BMSZ.Moment (Mode)
open DualSpace

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}


open MvPolynomial

variable {P T : Set (Module.End ℂ V)} {d n : ℕ}

/-- Adjoin a polynomial test that vanishes on T. A relation on its
nonzero set in P specializes on T to a nontrivial relation in the
original variables. -/
theorem open_relation (hP : TestBound P d) (hd : d ≤ n)
    (f : Module.End ℂ V → Fin n → ℂ)
    (hf : ∀ i, (fun x ↦ f x i) ∈ Zariski.functions (Module.End ℂ V))
    (p : Zariski.functions (Module.End ℂ V)) (hp : ∀ y ∈ T, p.val y = 0) :
    ∃ u : Zariski.functions (Module.End ℂ V), ∃ r : MvPolynomial (Fin n) ℂ, r ≠ 0 ∧
      (∀ x ∈ P, p.val x ≠ 0 → u.val x = 0) ∧ ∀ y ∈ T, u.val y = eval (f y) r := by
  let g (x) : Fin (n+1) → ℂ := Fin.cons (p.val x) (f x)
  have hg (i) : (fun x ↦ g x i) ∈ Zariski.functions (Module.End ℂ V) := by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact p.prop
    simpa only [g,Fin.cons_succ] using hf j
  have hn : ¬ Dominant P g := fun h ↦ (Nat.not_succ_le_self n) ((hP _ _ hg h).trans hd)
  unfold Dominant at hn
  push Not at hn
  obtain ⟨q,hq,hne⟩ := hn
  obtain ⟨a,r,hr,ha⟩ := cancel_test hne
  refine ⟨⟨_,substitute hg a⟩,r,hr,fun x hx he ↦ (ha (f x)).1 _ he (hq x hx),?_⟩
  intro y hy
  change eval (Fin.cons (p.val y) (f y)) a = eval (f y) r
  rw [hp y hy]
  exact (ha _).2

theorem vanish_closure {u : Module.End ℂ V → ℂ}
    (hu : u ∈ Zariski.functions (Module.End ℂ V)) (h : ∀ y ∈ P, u y = 0) :
    ∀ x ∈ @_root_.closure _ (Zariski.topology _) P, u x = 0 := by
  let := Zariski.topology (Module.End ℂ V)
  intro x hx
  by_contra hn
  obtain ⟨y,hy,hp⟩ := mem_closure_iff.mp hx {y | u y ≠ 0}
    (fun _ he ↦ ⟨u,hu,he,fun _ he ↦ he⟩) hn
  exact hy (h y hp)

variable [FiniteDimensional ℂ V]

theorem no_dominant {ys : DualPart} (hP : TestBound (shape Q ys) d) (hd : d ≤ n)
    (hc : T ⊆ shapeClosure Q ys) (he : Disjoint T (shape Q ys))
    (f : Module.End ℂ V → Fin n → ℂ)
    (hf : ∀ i, (fun x ↦ f x i) ∈ Zariski.functions (Module.End ℂ V)) :
    ¬ Dominant T f := by
  intro h
  obtain ⟨s,hfin,p,hp,hcover⟩ := boundary_cover hc he
  let := hfin.fintype
  choose u r hr hu hs using fun i ↦ open_relation hP hd f hf (p i) (hp i)
  have hz (x) (hx : x ∈ shape Q ys) : (∏ i, (u i).val x) = 0 := by
    obtain ⟨i,hi⟩ := hcover x hx
    exact Finset.prod_eq_zero (Finset.mem_univ i) (hu i x hx hi)
  have hm := Zariski.prod Finset.univ (fun i ↦ (u i).val) (fun i _ ↦ (u i).prop)
  apply (Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hr i) : ∏ i, r i ≠ 0)
  apply h
  intro x hx
  rw [map_prod]
  simp_rw [← fun i ↦ hs i x hx]
  exact vanish_closure hm hz _ (hc hx)

end BMSZ.AC.Boundary
