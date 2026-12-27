import CombUnipotent.Theory.FineCWRegular

/-! # Finite-index induction along the determinant kernel -/

noncomputable section

namespace BMSZ.Theory.FineCW
open BMSZ.Orbit
open FineExterior (Regular)
open Analysis.SectionTen.InductionStep
open scoped Classical

variable {G : Type} [Group G] (δ : G →* ℂ)

/-- The actual image works both when the determinant is trivial and
when its two values occur. -/
abbrev Index := Set.range δ

def origin : Index δ := ⟨1,1,map_one _⟩

theorem finite (h : ∀ g, δ g * δ g = 1) : Finite (Index δ) := by
  have hf : Set.Finite ({1,-1} : Set ℂ) := by simp
  apply (hf.subset (t := Set.range δ) ?_).to_subtype
  rintro _ ⟨g,rfl⟩
  exact sq_eq_one_iff.mp ((pow_two (δ g)).trans (h _))

def sectionAt (c : Index δ) : G := if c = origin δ then 1 else c.property.choose

theorem section_origin : sectionAt δ (origin δ) = 1 := ite_eq_left rfl

theorem section_value (c : Index δ) : δ (sectionAt δ c) = c.val := by
  unfold sectionAt
  split
  · subst c
    exact map_one _
  exact c.property.choose_spec

def shift (g : G) (c : Index δ) : Index δ :=
  ⟨δ g⁻¹ * c.val,g⁻¹ * sectionAt δ c,by rw [map_mul,section_value]⟩

theorem shift_one (c : Index δ) : shift δ 1 c = c := by
  apply Subtype.ext
  change δ (1 : G)⁻¹ * c.val = _
  rw [inv_one,map_one,one_mul]

theorem shift_mul (g k : G) (c : Index δ) :
    shift δ (g*k) c = shift δ k (shift δ g c) := by
  apply Subtype.ext
  change δ (g*k)⁻¹ * c.val = δ k⁻¹ * (δ g⁻¹ * c.val)
  rw [mul_inv_rev,map_mul,mul_assoc]

theorem shift_even (g : δ.ker) (c : Index δ) : shift δ g.val c = c := by
  apply Subtype.ext
  change δ g.val⁻¹ * c.val = _
  rw [show δ g.val⁻¹ = 1 from (g⁻¹ : δ.ker).property,one_mul]

def cocycle (g : G) (c : Index δ) : δ.ker :=
  ⟨(sectionAt δ c)⁻¹ * g * sectionAt δ (shift δ g c),by
    rw [MonoidHom.mem_ker,map_mul,map_mul,section_value]
    change δ (sectionAt δ c)⁻¹ * δ g * (δ g⁻¹ * c.val) = 1
    rw [mul_assoc,← mul_assoc (δ g),← map_mul,mul_inv_cancel,map_one,one_mul,
      ← section_value δ c,← map_mul,inv_mul_cancel,map_one]⟩

theorem cocycle_one (c : Index δ) : cocycle δ 1 c = 1 := by
  apply Subtype.ext
  simp [cocycle,shift_one]

theorem cocycle_mul (g k : G) (c : Index δ) :
    cocycle δ (g*k) c = cocycle δ g c * cocycle δ k (shift δ g c) := by
  apply Subtype.ext
  simp [cocycle,shift_mul,mul_assoc]

theorem cocycle_even (g : δ.ker) : cocycle δ g.val (origin δ) = g := by
  apply Subtype.ext
  simp [cocycle,shift_even,section_origin]

end BMSZ.Theory.FineCW
