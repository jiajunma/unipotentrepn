import CombUnipotent.Analysis.IntegralCycleFamilyDiagram

/-! # The two block determinant tests on the actual compact groups -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open InductionStep BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open MeasureTheory QuotientDual Symplectic PolynomialImage Heisenberg
open scoped Classical Fibres
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

variable {S A U R : ClassicalGroup} {s : Kind} {xs : DualPart}
  {l m n : ℕ} (d : ClassicalGroup.Diagram S A U R l m n)

def choice (A : ClassicalGroup) (δ : Bool) : A.G →* ℂ :=
  if δ then Moment.determinant A.native.defining.data.rep else 1

theorem choice_square (A : ClassicalGroup) (δ : Bool) (g : A.G) :
    choice A δ g * choice A δ g = 1 := by
  cases δ
  · exact one_mul _
  exact Two.Fock.full_square (A.native.defining.data.rep g)

/-- The full determinant on the ambient group is the product of the two
determinants even though the first block has its grading reversed. -/
theorem block (δ : Bool) (g : A.G) (y : U.G) :
    choice R δ (d.j g * d.ι y) = choice A δ g * choice U δ y := by
  cases δ
  · exact (one_mul _).symm
  change LinearMap.det (R.native.defining.data.rep (d.j g * d.ι y)).val.toLinearMap =
    LinearMap.det (A.native.defining.data.rep g).val.toLinearMap *
      LinearMap.det (U.native.defining.data.rep y).val.toLinearMap
  rw [← LinearMap.det_prodMap]
  erw [← LinearMap.det_conj _ d.space.e]
  congr 1
  apply LinearMap.ext
  intro v
  obtain ⟨x,rfl⟩ := d.space.e.surjective v
  change d.space.e ((R.native.defining.data.rep (d.j g * d.ι y)).val
    (d.space.e.symm (d.space.e x))) = _
  rw [LinearEquiv.symm_apply_apply]
  exact d.diagonal g y x

theorem restrict_left (δ : Bool) (g : A.G) : choice R δ (d.j g) = choice A δ g := by
  simpa only [map_one,mul_one] using block d δ g 1

theorem restrict_right (δ : Bool) (g : U.G) : choice R δ (d.ι g) = choice U δ g := by
  simpa only [map_one,one_mul] using block d δ 1 g

theorem from_compact (δ : Bool) (χ : A.G →* ℂ)
    (h : ∀ k : A.native.K, χ k = choice A δ k) : χ = choice A δ := by
  have e (g : A.G) : (χ * choice A δ) g = 1 := by
    apply Kernel.determines_of_surjective _ A.onto
    intro k hk
    rw [MonoidHom.mul_apply,show χ k = choice A δ k from h ⟨k,hk⟩,choice_square]
  exact MonoidHom.ext fun g ↦ mul_right_cancel₀ (char_nonzero (choice A δ) g)
    ((e g).trans (choice_square A δ g).symm)

theorem switched (k : Cases s xs) (h : k.val.2 = true) : s = .C ∨ s = .M := by
  obtain ⟨⟨p,b⟩,hk⟩ := k
  change b = true at h
  subst b
  cases s <;> simp [tests,oddFree] at hk ⊢

variable {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [ContinuousSMul ℂ X] {π : A.G →* (X →L[ℂ] X)} {w : MarkedCycle}
  (a : A.CoverData) {δ : Bool} (χ : UnitaryCharacter A.G)

/-- Transfer both input tests, with the determinant occurring precisely
when the case index turns on the orthogonal source twist. -/
theorem twist (hδ : δ = true → A.sig.kind = .B ∨ A.sig.kind = .D)
    (hc : χ.val = choice A δ) (h : onOrbit a xs π w) :
    onOrbit a xs (χ.twist π) (SectionTen.source w δ) := by
  cases δ
  · have hχ : χ.twist π = π := by
      apply MonoidHom.ext
      intro g
      change χ.val g • π g = _
      rw [hc]
      exact one_smul ℂ _
    rw [hχ]
    exact h
  obtain ⟨hw,F,f,hf,hp⟩ := h
  have ho := kind A
  have hd : A.space.d = 1 ∧ A.space.ε = 1 := by
    rw [ho.1,ho.2]
    rcases hδ rfl with h|h <;> rw [h] <;> exact ⟨rfl,rfl⟩
  have ht (k : A.native.K) :
      χ.val (A.native.K.subtype k) =
        Characters.character (shared A) 1 1 (compact a.standard.line k) := by
    rw [hc,Characters.character_det]
    rfl
  have hχ (g : A.G) : χ.val g * χ.val g = 1 := hc.symm ▸ choice_square A true g
  have hb : (A.native.paths a.finite).Doubles := fun j x ↦
    ((A.native.axes a.finite).axis j).add x x
  obtain ⟨g,hv,hh⟩ :=
    filtered_pair (index A xs) (shared_normal A) ho (shared_correction A) (shared_covers a)
      hd.1 hd.2 f hb 1 1 χ.val hχ ht hf hp hw
  rw [pow_one] at hh
  exact ⟨hw.source true,F,g,hv,hh⟩

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
