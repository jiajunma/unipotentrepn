import CombUnipotent.Cartans.RealParameterBConjugacy

/-! # The prescribed coset and its full signed stabilizer in type B -/

noncomputable section

namespace BMSZ.Counting.CartanB.Langlands
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Sum RealTorus Roots
variable {B G I : Type} (e : B ⊕ G ≃ I)

/-- The source coordinates of twice the weight in the chosen coset. -/
def doubledAt (ν : B ⊕ G → ℤ) (i : I) : ℤ :=
  2 * ν (e.symm i) + if coloring e i then 1 else 0

def coset (w : I → ℤ) : Prop := ∀ i, Even (w i) ↔ coloring e i = false

theorem in_coset (ν : B ⊕ G → ℤ) : coset e (doubledAt e ν) := by
  intro i
  cases h : coloring e i <;> simp [doubledAt,h]

theorem parameterize (w : I → ℤ) : coset e w ↔ ∃! ν, doubledAt e ν = w := by
  constructor
  · intro h
    let f : B ⊕ G → ℤ := fun b ↦ w (e b) / 2
    have hf : doubledAt e f = w := by
      funext i
      have hi := h i
      rw [Int.even_iff] at hi
      simp only [doubledAt,f,apply_symm_apply]
      cases he : coloring e i <;> simp [he] at hi ⊢ <;> omega
    refine ⟨f,hf,fun u hu ↦ ?_⟩
    funext b
    have he := congrFun (hu.trans hf.symm) (e b)
    simp only [doubledAt,symm_apply_apply] at he
    omega
  · rintro ⟨ν,rfl,_⟩
    exact in_coset e ν

theorem signed_even (g : SignedPerm I) (w : I → ℤ) (i : I) :
    Even (lattice (Equiv.refl _) g w (g.π i)) ↔ Even (w i) := by
  rw [lattice_apply]
  rcases Int.units_eq_one_or (unitSign g (g.π i)) with he|he <;> simp [he]

def preserves (g : SignedPerm I) : Prop :=
  ∀ w, coset e (lattice (Equiv.refl _) g w) ↔ coset e w

theorem full_integral (g : SignedPerm I) :
    preserves e g ↔ ∃! u : IntegralWeyl B G, block e u = g := by
  have he : (∃! u : IntegralWeyl B G, block e u = g) ↔ Fixes (coloring e) g.π := by
    rw [← block_range]
    exact ⟨fun h ↦ h.exists,fun ⟨x,hx⟩ ↦ ⟨x,hx,fun y hy ↦ block_inj e (hy.trans hx.symm)⟩⟩
  rw [he]
  constructor
  · intro h i
    have hi := (h _).mpr (in_coset e 0) (g.π i)
    rw [signed_even,in_coset e 0 i] at hi
    cases hx : coloring e i <;> cases hy : coloring e (g.π i) <;> simp_all
  · intro h w
    constructor
    · intro hs i
      simpa only [signed_even,h i] using hs (g.π i)
    · intro hs j
      obtain ⟨i,rfl⟩ := g.π.surjective j
      rw [signed_even,h i]
      exact hs i

variable {t s r : ℕ} {A : Type} [Fintype A]
  {o : B ⊕ G ≃ Axis t s r A} {d : ChoiceOfRoots t s r A}

theorem differential_formula (x : Parameter o d) (ν : B ⊕ G → ℤ) :
    differentialAt x ν =
      lattice (Equiv.refl _) x.chart (doubledAt o ν) + (d x.chart).twiceDelta := by
  funext i
  simp only [differentialAt,baseWeight,Pi.add_apply,Directions.twiceWeight,twice,lattice,
    AddMonoidHom.coe_mk,ZeroHom.coe_mk,Pi.zero_apply,doubledAt,coloring,residue,
    refl_symm,refl_apply]
  by_cases h : (o.symm (x.chart.π.symm i)).isRight = true <;> simp [h] <;> ring

end BMSZ.Counting.CartanB.Langlands
