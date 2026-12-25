import CombUnipotent.Construction.Support

/-! # Comparing the two domains in Propositions 4.11 and 5.3 -/

namespace BMSZ.Construction
open Analysis (Kind)
open DualPart Orbit Counting

variable {xs : DualPart} {s : Kind} {z : Signs} {b : Bool}

abbrev Standard (xs : DualPart) (s : Kind) (z : Signs) :=
  AtKind xs s z × Fin (twists xs s)

noncomputable def standardCycle (t : Standard xs s z) :=
  t.1.val.cycle (t.2.castLE (twists_le xs s))

abbrev BDAt (xs : DualPart) (b : Bool) (z : Signs) :=
  {t : BDExt xs b × Fin 2 // t.1.val.1.classicalSpace.gradingSignature = z}

abbrev CMAt (xs : DualPart) (s : Kind) (z : Signs) :=
  {t : CMExt xs (root s) // t.val.1.classicalSpace.gradingSignature = z}

def toBD (hs : s = ordinary (bdLabel b)) (t : Standard xs s z) : BDAt xs b z := by
  let p := t.1.val
  have hk : ordinary p.t.γ = ordinary (bdLabel b) := t.1.property.1.trans hs
  have hp : BDParam xs b p.t p.w := by
    refine ⟨mem_bdSpecial.mpr ⟨hk,special_of_extended p.mem⟩,?_⟩
    rw [← selections_of_ordinary hk]
    exact (extended_iff.mp p.mem).2
  refine ⟨(⟨(p.t,p.w),hp⟩,t.2.castLE (twists_le xs s)),?_⟩
  change p.t.classicalSpace.gradingSignature = z
  rw [PBP.gradingSignature_eq]; exact t.1.property.2

def bdEquiv (h : OrbitInput xs (bdLabel b)) (hs : s = ordinary (bdLabel b))
    (ht : twists xs s = 2) (z : Signs) :
    Standard xs s z ≃ BDAt xs b z where
  toFun := toBD hs
  invFun t :=
    let p := t.val.1.property
    (⟨⟨_,_,h.of_ordinary p.type.symm,p.mem⟩,p.type.trans hs.symm,by
      have ht := t.property; rw [PBP.gradingSignature_eq] at ht; exact ht⟩,
      ⟨t.val.2.val,by rw [ht]; exact t.val.2.isLt⟩)
  left_inv _ := rfl
  right_inv _ := rfl

def toCM (hs : ∀ γ, ordinary γ = s → γ = root s) (t : Standard xs s z) : CMAt xs s z := by
  let p := t.1.val
  refine ⟨⟨(p.t,p.w),?_⟩,?_⟩
  · have he := p.mem
    rw [hs p.t.γ t.1.property.1] at he
    exact he
  · change p.t.classicalSpace.gradingSignature = z
    rw [PBP.gradingSignature_eq]; exact t.1.property.2

def cmEquiv (h : OrbitInput xs (root s)) (hr : quaternionic s = false)
    (hs : ∀ γ, ordinary γ = s → γ = root s) (ht : twists xs s = 1) (z : Signs) :
    Standard xs s z ≃ CMAt xs s z where
  toFun := toCM hs
  invFun t :=
    let he := ((mem_extended _ _ _ _).mp t.val.property).2.1
    (⟨⟨t.val.val.1,t.val.val.2,he.symm ▸ h,by
      have hm := t.val.property; rwa [he]⟩,
      (congrArg ordinary he).trans (root_ordinary hr),by
      have hz := t.property; rw [PBP.gradingSignature_eq] at hz; exact hz⟩,⟨0,by omega⟩)
  left_inv t := by
    apply Prod.ext
    · rfl
    · apply Fin.ext
      change 0 = t.2.val
      have := t.2.isLt
      omega
  right_inv _ := rfl

theorem standardCM (h : OrbitInput xs (root s)) (hr : quaternionic s = false)
    (hs : ∀ γ, ordinary γ = s → γ = root s) (ht : twists xs s = 1) (t : Standard xs s z) :
    standardCycle t = cmCycle xs (root s) (cmEquiv h hr hs ht z t).val := by
  have he : t.2.castLE (twists_le xs s) = 0 := by
    apply Fin.ext; change t.2.val = 0
    have := t.2.isLt; omega
  rw [standardCycle,he,Node.cycle,ACResult.pre_zero]; rfl

theorem transport_bijOn {A B C : Type} {P : A → Prop} {T : Set C} {f : A → C} {g : B → C}
    (h : Set.BijOn f {a | P a} T) (e : B ≃ {a // P a}) (he : ∀ b, g b = f (e b).val) :
    Function.Injective g ∧ Set.range g = T := by
  constructor
  · intro x y hxy
    rw [he,he] at hxy
    exact e.injective (Subtype.ext (h.injOn (e x).property (e y).property hxy))
  · ext c
    constructor
    · rintro ⟨b,rfl⟩
      rw [he]; exact h.mapsTo (e b).property
    · intro hc
      obtain ⟨a,ha,rfl⟩ := h.surjOn hc
      exact ⟨e.symm ⟨a,ha⟩,by rw [he,e.apply_symm_apply]⟩

end BMSZ.Construction
