import CombUnipotent.Analysis.IntegralInfinitesimalChart

/-! # Reduction to the two assignments at actual representatives -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.OrbitFibre
open Module BMSZ.Orbit MvPolynomial
open scoped Classical TensorProduct

universe u g w
variable {G H : Type*} [Group G] {V W : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] {ι : Type u} [Fintype ι]
  [Algebra (Poly V) (MvPolynomial ι ℂ)] [Algebra (Poly W) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly V) (Poly W) (MvPolynomial ι ℂ)]
  [SMulCommClass (Poly V) ℂ (MvPolynomial ι ℂ)]
  [IsScalarTower ℂ (Poly V) (MvPolynomial ι ℂ)] [IsScalarTower ℂ (Poly W) (MvPolynomial ι ℂ)]
  {a : G → MvPolynomial ι ℂ → MvPolynomial ι ℂ} {b : TargetMove (Poly V) (Poly W) H a}
  {α : (ι → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W)} {β : (ι → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)}


variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V} {xs : DualPart}

namespace Polarized
variable {M : Type u} [AddCommGroup M] [Module (Poly V) M] [Module ℂ M] [IsScalarTower ℂ (Poly V) M]
  {t : G → M →+ M} {x : Module.End ℂ W}
  {B C : Type*} [AddCommGroup B] [AddCommGroup C] {K : Type*} {i : K → H}
  {ω : ClassOf.{u} K C} {c : Polarized P Q xs α β}

/-- The nonempty case uses the actual point of the joint fibre. -/
inductive Contribution (c : Polarized P Q xs α β) (b : TargetMove (Poly V) (Poly W) H a)
    (t : G → M →+ M) (x : Module.End ℂ W) (i : K → H) (ω : ClassOf.{u} K C) : C → Prop
  | empty (he : points P Q xs β x = ∅) : Contribution c b t x i ω 0
  | over {L : Type g} [Group L] {z : ι → ℂ}
      {σ : L →* Module.End ℂ (Fibre M (P.momentRight Q (β z)))}
      {ρ : G →* Module.End ℂ (tensorFibre x (Poly V) (MvPolynomial ι ℂ) M)}
      (hz : z ∈ points P Q xs β x) (d : Transitive a t (c.above hz) ρ σ)
      (r : ∀ k, Partner b t (aeval (R := ℂ) z).toLinearMap σ (i k)) :
      Contribution c b t x i ω (ω.value fun k w ↦ (r k).descended w)

theorem Contribution.term {v : C} (h : Contribution.{u,g} c b t x i ω v)
    (hx : HasColumns x xs) : Term.{u,g} b t (input Q xs) x i ω v := by
  cases h with
  | empty he => exact .missing (c.no_point hx he)
  | over hz d r => exact .over d r

variable [PartialOrder B] [PartialOrder C]
  {D : Associated.{u} (Poly V) G B} {E : Associated.{u} (Poly W) H C}
  {θ : B →+ C}

structure Representatives (c : Polarized P Q xs α β)
    (D : Associated.{u} (Poly V) G B) (E : Associated.{u} (Poly W) H C)
    (θ : B →+ C) (b : TargetMove (Poly V) (Poly W) H a) (t : G → M →+ M) where
  n : ℕ
  x : Fin n → Module.End ℂ W
  in_slice : ∀ j, x j ∈ P.p
  columns : ∀ j, HasColumns (x j) xs
  K : Fin n → Type w
  incl : ∀ j, K j → H
  fixes : ∀ j, Fixes b (incl j) (x j)
  weight : ∀ j, ClassOf.{u} (K j) C
  coherent : (∃ m, power (Theta (Poly V) (Poly W) a t) (output P xs) m = ⊥) →
    E.valid (b.action t)
  associated : E.valid (b.action t) →
    (∀ j m, Subsingleton (Fibre (Layer (Theta (Poly V) (Poly W) a t) (output P xs) (m+1)) (x j))) →
    E.value (b.action t) = ∑ j, (weight j).value ((fixes j).target t)
  geometric : ∃ f : Fin n → C, (∀ j, Contribution.{u,g} c b t (x j) (incl j) (weight j) (f j)) ∧
    θ (D.value t) = ∑ j, f j

def Representatives.toAtOrbits (s : Representatives c D E θ b t) :
    AtOrbits D E θ b (input Q xs) (output P xs) t where
  n := s.n
  x := s.x
  K := s.K
  incl := s.incl
  fixes := s.fixes
  weight := s.weight
  openPoint j := fun _ hp ↦ RingHom.mem_ker.mpr
    (hp _ (s.in_slice j) (fun n ↦ (s.columns j n).le))
  reduced j := c.reduced_at (s.columns j)
  coherent := s.coherent
  associated := s.associated
  geometric := by
    obtain ⟨f,hf,he⟩ := s.geometric
    exact ⟨f,fun j ↦ (hf j).term (s.columns j),he⟩

theorem reduced (c : Polarized P Q xs α β)
    (s : ∀ {F : Type u} [AddCommGroup F] [Module (Poly V) F]
      [Module ℂ F] [IsScalarTower ℂ (Poly V) F] (t : G → F →+ F),
      D.valid t → input Q xs ≤ Module.annihilator (Poly V) F →
      Nonempty (Representatives c D E θ b t)) :
    Reduced D E θ b (input Q xs) := by
  refine regular_reduced (S := (Q.p : Set (Module.End ℂ V))) (T := (P.p : Set (Module.End ℂ W)))
    c.source_map c.target_map c.regular c.target ?_ ?_
  · intro z
    rw [c.adj]
    exact P.momentLeft_mem_p Q c.dual (β z)
      (by rw [← c.onto]; exact LinearMap.mem_range_self _ _)
  intro F _ _ _ _ t ht hi
  obtain ⟨r⟩ := s t ht hi
  exact ⟨r.toAtOrbits⟩

end Polarized

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre
