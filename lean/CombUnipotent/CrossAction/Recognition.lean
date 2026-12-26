import CombUnipotent.CrossAction.Splitting

/-! # Recognizing a finite representation by intertwining dimensions -/

noncomputable section

namespace BMSZ.Counting.CrossAction
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open JInduction
variable {G H I J V W : Type} [Group G] [Group H] [Group I] [Group J]
  [Finite G] [Finite H] [Finite I] [Finite J]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

variable {A : Representation ℂ G V} {B : Representation ℂ G W}

abbrev size (f : A.IntertwiningMap B) := finrank ℂ (LinearMap.range f.toLinearMap)

omit [Finite G] [FiniteDimensional ℂ V] in
theorem max_map (A : Representation ℂ G V) (B : Representation ℂ G W) :
    ∃ f : A.IntertwiningMap B, ∀ g : A.IntertwiningMap B, size g ≤ size f := by
  let s := Set.range (size (A := A) (B := B))
  have hn : s.Nonempty := ⟨_,0,rfl⟩
  have hb : BddAbove s := by
    refine ⟨finrank ℂ W,?_⟩
    rintro _ ⟨f,rfl⟩
    exact Submodule.finrank_le _
  obtain ⟨f,hf⟩ := Nat.sSup_mem hn hb
  refine ⟨f,fun g ↦ ?_⟩
  rw [hf]
  exact le_csSup hb ⟨g,rfl⟩

omit [FiniteDimensional ℂ V] in
theorem max_image (f : A.IntertwiningMap B) (hf : ∀ g : A.IntertwiningMap B, size g ≤ size f)
    (g : (kernel f).IntertwiningMap B) (x) : ∃ v, f v = g x := by
  obtain ⟨r,hr⟩ := retract (inclusion f) (incl_injective f)
  let k := f + g.comp r
  have hrange : LinearMap.range f.toLinearMap ≤ LinearMap.range k.toLinearMap := by
    rintro _ ⟨v,rfl⟩
    refine ⟨v - inclusion f (r v),?_⟩
    change f (v - inclusion f (r v)) + g (r (v - inclusion f (r v))) = f v
    rw [map_sub,map_sub,incl_zero,hr,sub_self,map_zero,add_zero,sub_zero]
  have he : LinearMap.range f.toLinearMap = LinearMap.range k.toLinearMap :=
    Submodule.eq_of_le_of_finrank_le hrange (hf k)
  change g x ∈ LinearMap.range f.toLinearMap
  rw [he]
  refine ⟨inclusion f x,?_⟩
  change f (inclusion f x) + g (r (inclusion f x)) = g x
  rw [incl_zero,hr,zero_add]

/-- Equalities of the dimensions of the Hom spaces into two targets. -/
def Tests (A : Representation ℂ G V) (B : Representation ℂ G W) : Prop :=
  ∀ X : FDRep ℂ G, finrank ℂ ((realize X).IntertwiningMap A) =
    finrank ℂ ((realize X).IntertwiningMap B)

theorem Tests.embeds (h : Tests A B) : ∃ f : A.IntertwiningMap B, Function.Injective f := by
  obtain ⟨f,hf⟩ := max_map A B
  let u : (kernel f).IntertwiningMap A →ₗ[ℂ] (kernel f).IntertwiningMap B :=
    post (MonoidHom.id _) (kernel f) f
  have hs : Function.Surjective u := by
    obtain ⟨s,hs⟩ := inner_inverse f
    intro g
    refine ⟨s.comp g,IntertwiningMap.ext (LinearMap.ext ?_)⟩
    intro x
    change f (s (g x)) = g x
    obtain ⟨v,hv⟩ := max_image f hf g x
    rw [← hv,hs]
  have he : finrank ℂ ((kernel f).IntertwiningMap A) =
      finrank ℂ ((kernel f).IntertwiningMap B) := h (FDRep.of (kernel f))
  have hi : Function.Injective u := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mpr hs
  have hz : inclusion f = 0 := hi (by
    rw [map_zero]
    exact IntertwiningMap.ext (LinearMap.ext (fun x ↦ incl_zero f x)))
  refine ⟨f,(injective_iff_map_eq_zero f).mpr ?_⟩
  intro x hx
  exact congrArg (fun a : (kernel f).IntertwiningMap A ↦ a ⟨x,hx⟩) hz

theorem Tests.equiv (h : Tests A B) : Nonempty (A.Equiv B) := by
  obtain ⟨f,hf⟩ := h.embeds
  obtain ⟨g,hg⟩ := Tests.embeds (A := B) (B := A) (fun X ↦ (h X).symm)
  have he := le_antisymm (LinearMap.finrank_le_finrank_of_injective hf)
    (LinearMap.finrank_le_finrank_of_injective hg)
  exact ⟨f.ofBijective ⟨hf,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hf⟩⟩

theorem char_iff : A.character = B.character ↔ Nonempty (A.Equiv B) := by
  constructor
  · intro he
    apply Tests.equiv
    intro X
    apply Nat.cast_injective (R := ℂ)
    rw [mean_hom,mean_hom,he]
  · rintro ⟨e⟩
    exact char_iso e

end BMSZ.Counting.CrossAction
