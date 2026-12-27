import CombUnipotent.Analysis.IntegralFibreTerm

/-! # The reduced-module identity of Proposition 8.12 -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.OrbitFibre
open Module
open scoped Classical

universe u g w
variable {G H : Type*} [Group G] {V W : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  {A M : Type u} [CommRing A] [Algebra ℂ A]
  [Algebra (Poly V) A] [Algebra (Poly W) A]
  [SMulCommClass (Poly V) (Poly W) A] [SMulCommClass (Poly V) ℂ A]
  [IsScalarTower ℂ (Poly W) A] [IsScalarTower ℂ (Poly V) A]
  [AddCommGroup M] [Module (Poly V) M] [Module ℂ M] [IsScalarTower ℂ (Poly V) M]
  {a : G → A → A} {u : G → M →+ M} {x : Module.End ℂ W}
  {I : Ideal (Poly V)} {J : Ideal (Poly W)} {b : TargetMove (Poly V) (Poly W) H a}
  {C : Type*} [AddCommGroup C]

variable {B : Type*} [AddCommGroup B] [PartialOrder B] [PartialOrder C]
  {D : Associated.{u} (Poly V) G B} {E : Associated.{u} (Poly W) H C}
  {θ : B →+ C}

/-- The remaining geometric inputs at the open orbit representatives,
with separate identifications of the two cycle assignments. -/
structure AtOrbits (D : Associated.{u} (Poly V) G B) (E : Associated.{u} (Poly W) H C)
    (θ : B →+ C) (b : TargetMove (Poly V) (Poly W) H a) (I : Ideal (Poly V))
    (J : Ideal (Poly W)) (u : G → M →+ M) where
  n : ℕ
  x : Fin n → Module.End ℂ W
  K : Fin n → Type w
  incl : ∀ j, K j → H
  fixes : ∀ j, Fixes b (incl j) (x j)
  weight : ∀ j, ClassOf.{u} (K j) C
  openPoint : ∀ j, J ≤ (point (x j)).asIdeal
  reduced : ∀ j, ∃ d, ev (x j) d ≠ 0 ∧
    RadicalOff (I.map (algebraMap (Poly V) A)) (algebraMap (Poly W) A d)
  coherent : (∃ m, power (Theta (Poly V) (Poly W) a u) J m = ⊥) → E.valid (b.action u)
  associated : E.valid (b.action u) →
    (∀ j m, Subsingleton (Fibre (Layer (Theta (Poly V) (Poly W) a u) J (m+1)) (x j))) →
    E.value (b.action u) = ∑ j, (weight j).value ((fixes j).target u)
  geometric : ∃ c : Fin n → C, (∀ j, Term.{u,g} b u I (x j) (incl j) (weight j) (c j)) ∧
    θ (D.value u) = ∑ j, c j

theorem proposition_8_12 (s : AtOrbits D E θ b I J u)
    (hi : I ≤ Module.annihilator (Poly V) M)
    (hr : J.map (algebraMap (Poly W) A) ≤ (I.map (algebraMap (Poly V) A)).radical)
    (hj : (J.map (algebraMap (Poly W) A)).FG) :
    E.valid (b.action u) ∧ E.value (b.action u) = θ (D.value u) := by
  obtain ⟨l,hl⟩ := Transport.of_radical hr hj
  have h1 : power M I 1 = ⊥ := by
    rw [power,pow_one]
    apply eq_bot_iff.mpr
    exact Submodule.smul_le.mpr fun r h _ _ ↦ Module.mem_annihilator.mp (hi h) _
  have hs := (diagonal (Poly V) (Poly W) a u).mkQ_surjective
  have hvalid := s.coherent ⟨_,Image.bounded _ hl hs h1⟩
  have hz (j : Fin s.n) (m : ℕ) :
      Subsingleton (Fibre (Layer (Theta (Poly V) (Poly W) a u) J (m+1)) (s.x j)) := by
    obtain ⟨d,hd,hf⟩ := s.reduced j
    exact higher_fibre hs hi hr hf hd (s.openPoint j) m
  obtain ⟨c,hc,he⟩ := s.geometric
  refine ⟨hvalid,?_⟩
  rw [s.associated hvalid hz,he]
  exact Finset.sum_congr rfl fun j _ ↦ (hc j).compute hi (s.fixes j)

omit [Module ℂ M] [IsScalarTower ℂ (Poly V) M] in
theorem reduced
    (hr : J.map (algebraMap (Poly W) A) ≤ (I.map (algebraMap (Poly V) A)).radical)
    (hj : (J.map (algebraMap (Poly W) A)).FG)
    (s : ∀ {F : Type u} [AddCommGroup F] [Module (Poly V) F]
      [Module ℂ F] [IsScalarTower ℂ (Poly V) F] (t : G → F →+ F),
      D.valid t → I ≤ Module.annihilator (Poly V) F → Nonempty (AtOrbits D E θ b I J t)) :
    Reduced D E θ b I := by
  intro F _ _ t ht hi
  let _ : Module ℂ F := Module.compHom F (algebraMap ℂ (Poly V))
  have : IsScalarTower ℂ (Poly V) F := IsScalarTower.of_compHom _ _ _
  obtain ⟨S⟩ := s t ht hi
  exact proposition_8_12 S hi hr hj

end BMSZ.Analysis.SectionTen.Moment.OrbitFibre
