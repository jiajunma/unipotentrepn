import CombUnipotent.Cartans.Lists

/-! # The orbit character formula of Theorem 4.5 restricted to the integral Weyl group -/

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

/-- A finite realization of (4.6) and Theorem 4.5 at the character level.
The ambient group is the cross-action group, before restriction to G. -/
structure OrbitTable (G : Type) [Group G] where
  ambient : Type
  [group : Group ambient]
  [finite : Finite ambient]
  incl : G →* ambient
  inj : Function.Injective incl
  C : Type
  [index : Fintype C]
  stab : C → Subgroup ambient
  sign (c : C) : stab c →* ℂ
  quadratic (c : C) (x : stab c) : sign c x * sign c x = 1

attribute [instance] OrbitTable.group OrbitTable.finite OrbitTable.index

namespace OrbitTable
variable (T : OrbitTable G)

def term (c : T.C) (g : G) :=
  (ind (T.stab c).subtype (characterLine (T.sign c))).character (T.incl g)

/-- The character identity of Theorem 4.5. -/
def Standard (ρ : Representation ℂ G V) : Prop :=
  ∀ g, ρ.character g = ∑ c, T.term c g

variable {A : Blocks} (π : T.C → A.K)

def groupAt (π : T.C → A.K) (k : A.K) (g : G) :=
  ∑ c with π c = k, T.term c g

def Fit (A : Blocks) (π : T.C → A.K) (σ : Representation ℂ G W) : Prop :=
  ∀ k, Matches σ (T.groupAt (A := A) π k) (A.entry k)

omit [Finite G] [FiniteDimensional ℂ V] in
theorem regroup {ρ : Representation ℂ G V} (hc : T.Standard ρ) (g : G) :
    ρ.character g = ∑ k : ↥(univ.image π), T.groupAt (A := A) π k.val g := by
  rw [hc]
  exact (sum_fiberwise_of_maps_to (s := univ) (t := univ.image π) (g := π)
    (fun c h ↦ mem_image_of_mem π h) (fun c ↦ T.term c g)).symm.trans
      (sum_subtype _ (fun _ ↦ Iff.rfl) _)

omit [FiniteDimensional ℂ W] in
theorem supported {σ : Representation ℂ G W} (hm : T.Fit A π σ)
    (k : A.K) (hh : 0 < height (A.entry k)) : k ∈ univ.image π := by
  by_contra hn
  have he : univ.filter (fun c ↦ π c = k) = ∅ :=
    filter_eq_empty_iff.mpr fun c hc h ↦ hn (mem_image.mpr ⟨c,hc,h⟩)
  have ht := (hm k).mean_eq
  let := Fintype.ofFinite G
  simp [groupAt,he,Wreath.mean_eq] at ht
  exact (Nat.cast_ne_zero.mpr hh.ne') ht.symm

omit [FiniteDimensional ℂ W] in
def keep {σ : Representation ℂ G W} (hm : T.Fit A π σ) :
    A.places ≃ Σ k : ↥(univ.image π), Fin (height (A.entry k.val)) where
  toFun x := ⟨⟨x.1,T.supported π hm x.1 (lt_of_le_of_lt (Nat.zero_le _) x.2.isLt)⟩,x.2⟩
  invFun y := ⟨y.1.val,y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem multiplicity {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (hc : T.Standard ρ) (hm : T.Fit A π σ) :
    finrank ℂ (σ.IntertwiningMap ρ) = Nat.card A.places := by
  rw [Nat.card_congr (T.keep π hm), Nat.card_sigma]
  apply Nat.cast_injective (R := ℂ)
  simp only [mean_hom, T.regroup π hc, sum_mul, mean_sum, Nat.card_fin, Nat.cast_sum]
  exact sum_congr rfl fun k _ ↦ (hm k.val).mean_eq

end OrbitTable

end BMSZ.Counting.Cartans
