import CombUnipotent.Continuation.Equation

/-! # Character comparisons before any Cartan multiplicities are taken -/

noncomputable section

namespace BMSZ.Counting.Cartans
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open JInduction
open Analysis (Kind)
open DualPart DualPart.Weyl Orbit Symbols Wreath.Source
variable {G H V W : Type} [Group G] [Group H] [Finite G] [Finite H]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

/-- A single inducing block and the simple module tested against it. -/
structure Block where
  K : Type
  [group : Group K]
  [finite : Finite K]
  label : FDRep ℂ K
  source : FDRep ℂ K

attribute [instance] Block.group Block.finite

def block (A : Representation ℂ G V) (B : Representation ℂ G W) : Block where
  K := G
  label := FDRep.of A
  source := FDRep.of B

abbrev dim (b : Block) :=
  finrank ℂ ((realize b.label).IntertwiningMap (realize b.source))

def product (a b : Block) : Block :=
  block (outer (realize a.label) (realize b.label)) (outer (realize a.source) (realize b.source))

theorem dim_product (a b : Block) : dim (product a b) = dim a * dim b :=
  outer_hom (realize a.label) (realize b.label) (realize a.source) (realize b.source)

def height : Option Block → ℕ
  | none => 0
  | some b => dim b

def tensor (a b : Option Block) : Option Block :=
  a.bind fun x ↦ b.map (product x)

theorem height_tensor (a b : Option Block) : height (tensor a b) = height a * height b := by
  cases a <;> cases b <;> simp [height,tensor,dim_product]

/-- A missing block requires a zero character. For an actual block
compare both characters after the same change of coordinates. -/
def Matches (A : Representation ℂ G V) (f : G → ℂ) : Option Block → Prop
  | none => ∀ g, f g = 0
  | some b => ∃ e : G ≃* b.K, (∀ g, f g = (realize b.source).character (e g)) ∧
      ∀ g, A.character g = (realize b.label).character (e g)

omit [FiniteDimensional ℂ V] in
theorem Matches.mean_eq {A : Representation ℂ G V} {f : G → ℂ} {b : Option Block}
    (h : Matches A f b) :
    mean (fun g ↦ f g * A.character g⁻¹) = (height b : ℂ) := by
  cases b with
  | none =>
    let := Fintype.ofFinite G
    change ∀ g, f g = 0 at h
    simp [h,Wreath.mean_eq,height]
  | some b =>
    obtain ⟨e,he,he'⟩ := h
    rw [height,dim,mean_hom]
    exact mean_equiv e.toEquiv fun g ↦ by rw [he,he',map_inv]; rfl

end BMSZ.Counting.Cartans
