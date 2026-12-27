import CombUnipotent.Cartans.RealParameterDConjugacy

/-! # The source coset and its full type D stabilizer -/

noncomputable section

namespace BMSZ.Counting.CartanD.Langlands
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open CartanB.Langlands (signed_even)
open CartanB (lattice residue Directions)
open Sum RealTorus Roots
variable {B G I : Type} (e : B ⊕ G ≃ I)

/-- The source coordinates of twice the weight in the chosen coset. -/
def doubledAt (ν : B ⊕ G → ℤ) (i : I) : ℤ :=
  2 * ν (e.symm i) + if coloring e i then 0 else 1

def coset (w : I → ℤ) : Prop := ∀ i, Even (w i) ↔ coloring e i = true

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

def preserves (g : SignedPerm I) : Prop :=
  ∀ w, coset e (lattice (Equiv.refl _) g w) ↔ coset e w

theorem full_integral (g : SignedPerm I) :
    preserves e g ↔ ∃! u : CartanSp.Cross B G, block e u = g := by
  have he : (∃! u : CartanSp.Cross B G, block e u = g) ↔ Fixes (coloring e) g.π := by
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

theorem full_cross [Fintype I] [Fintype B] [Fintype G] (g : SignedPerm I) :
    preserves e g ∧ parity g = 1 ↔ ∃! u : Wreath.joint B G, block e u.val = g := by
  rw [full_integral]
  have hp (u : CartanSp.Cross B G) : u ∈ Wreath.joint B G ↔ parity (block e u) = 1 := by
    change parity (blocks u) = 1 ↔ parity (rename e (blocks u)) = 1
    rw [parity_rename]
  constructor
  · rintro ⟨⟨u,rfl,_⟩,h⟩
    exact ⟨⟨u,(hp _).mpr h⟩,rfl,fun v hv ↦ Subtype.ext (block_inj e hv)⟩
  · rintro ⟨u,rfl,_⟩
    exact ⟨⟨u.val,rfl,fun v hv ↦ block_inj e hv⟩,(hp _).mp u.property⟩

open CartanB.Langlands (Axis)
variable {t s r n : ℕ} {A : Type} [Fintype A]
  {e : B ⊕ G ≃ Merged t s r A} {o : Axis t s r A ≃ Fin n}

theorem differential_formula (x : Parameter e o) (ν : B ⊕ G → ℤ) :
    differentialAt x ν =
      lattice (Equiv.refl _) (Merge t s r A x.chart) (doubledAt (order e) ν) +
        delta o (Merge t s r A x.chart) := by
  funext i
  simp only [differentialAt,base,ξ,half_eq,Pi.add_apply,Directions.twiceWeight,twice,CartanB.lattice,
    AddMonoidHom.coe_mk,ZeroHom.coe_mk,Pi.zero_apply,doubledAt,coloring,residue,
    refl_symm,refl_apply]
  by_cases h : ((order e).symm ((Merge t s r A x.chart).π.symm i)).isRight = true <;>
    simp [h] <;> ring

end BMSZ.Counting.CartanD.Langlands
