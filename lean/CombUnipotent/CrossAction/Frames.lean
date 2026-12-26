import CombUnipotent.CrossAction.Cor615

/-! # Unoriented and oriented parameters in Counting Proposition 6.13 -/

noncomputable section

namespace BMSZ.Counting.CrossAction
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

variable {G H A C : Type} [Group G] [Group H] [MulAction G A] [MulAction H C]
  {ι : G →* H} {m : A → C}

/-- Restricting a framed parameter to its factors. The pieces and the
orientation distinguish conjugacy classes. A split real form may have
only one orientation even when the inclusion of Weyl groups has index two. -/
structure Frames (ι : G →* H) (m : A → C) where
  split : C → A
  read (x : A) : split (m x) = x
  side : C → Bool
  neutral (x : A) : side (m x) = false
  separate {c d : C} : split c = split d → side c = side d → c = d
  cross (w : G) (x : A) : m (w • x) = ι w • m x

namespace Frames
variable (F : Frames ι m)

theorem injective (F : Frames ι m) : Function.Injective m := Function.LeftInverse.injective F.read

theorem in_image (z : C) : z ∈ Set.range m ↔ F.side z = false := by
  constructor
  · rintro ⟨a,rfl⟩
    exact F.neutral a
  · intro h
    exact ⟨F.split z,F.separate (F.read _) ((F.neutral _).trans h.symm)⟩

def Single : Prop := ∀ z, F.side z = false

def Doubled : Prop := ∀ w ∉ ι.range, ∀ z, F.side (w • z) = !(F.side z)

theorem single (h : F.Single) : Function.Bijective m :=
  ⟨F.injective,fun z ↦ (F.in_image z).mpr (h z)⟩

def sheet (m : A → C) (w : H) (p : Bool × A) : C :=
  if p.1 then w • m p.2 else m p.2

theorem sheet_side (h : F.Doubled) {w : H} (hw : w ∉ ι.range) (p : Bool × A) :
    F.side (sheet m w p) = p.1 := by
  rcases p with ⟨_|_,x⟩ <;> simp [sheet,h w hw,F.neutral]

theorem double (h : F.Doubled) {w : H} (hw : w ∉ ι.range) :
    Function.Bijective (sheet m w) := by
  constructor
  · rintro ⟨a,x⟩ ⟨b,y⟩ he
    have e : a = b := (F.sheet_side h hw (a,x)).symm.trans
      ((congrArg F.side he).trans (F.sheet_side h hw (b,y)))
    subst b
    cases a
    · exact Prod.ext rfl (F.injective he)
    · exact Prod.ext rfl (F.injective ((MulAction.bijective w).injective he))
  · intro z
    cases hz : F.side z with
    | false =>
      obtain ⟨x,hx⟩ := (F.in_image z).mpr hz
      exact ⟨(false,x),hx⟩
    | true =>
      have hh := h w hw (w⁻¹ • z)
      rw [smul_inv_smul,hz] at hh
      obtain ⟨x,hx⟩ := (F.in_image (w⁻¹ • z)).mpr (by simpa using hh.symm)
      exact ⟨(true,x),by simp [sheet,hx]⟩

/-- Orientations exclude all stabilizer elements outside the product.
This statement is also valid if the subgroup is the whole group. -/
theorem preserves (h : F.Doubled) {w : H} {x y : A} (he : w • m x = m y) :
    w ∈ ι.range := by
  by_contra hw
  have e := h w hw (m x)
  simp [he,F.neutral] at e

/-- For the induction formula the two sheets are required only when
the subgroup is proper. -/
def Oriented : Prop := F.Doubled ∧ (Function.Surjective ι → F.Single)

theorem reaches (h : F.Oriented) (z : C) : ∃ a, ∃ w : H, w • m a = z := by
  by_cases hs : Function.Surjective ι
  · obtain ⟨a,rfl⟩ := (F.single (h.2 hs)).surjective z
    exact ⟨a,1,one_smul _ _⟩
  · unfold Function.Surjective at hs
    push Not at hs
    obtain ⟨w,hw⟩ := hs
    obtain ⟨⟨_|_,a⟩,he⟩ := (F.double h.1 (w := w) (by
      rintro ⟨x,hx⟩
      exact hw x hx)).surjective z
    · exact ⟨a,1,by simpa [sheet] using he⟩
    · exact ⟨a,w,he⟩

end Frames

end BMSZ.Counting.CrossAction
