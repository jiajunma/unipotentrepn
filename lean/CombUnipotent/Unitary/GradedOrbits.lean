import CombUnipotent.Unitary.GradedFixed
import CombUnipotent.Unitary.MatrixBijection

/-! # Counting the actual graded conjugacy classes and comparison with real nilpotent classes -/

noncomputable section

namespace BMSZ.TypeA.Induction.Graded
open BMSZ.Orbit BMSZ.Orbit.SYD Module LinearMap

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {T : Module.End ℂ V} {N : Module.End ℂ W} {F E : SYD} {xs : DualPart}

variable {C : Sides V} {D : Sides W} {μ : YoungDiagram} {cv : Bool}

theorem Related.refl (C : Sides V) (T : Module.End ℂ V) : Related C C T T :=
  ⟨LinearEquiv.refl _ _,fun _ ↦ rfl,fun _ _ ↦ rfl⟩

theorem Related.symm (h : Related C D T N) : Related D C N T := by
  obtain ⟨f,hf,hg⟩ := h
  refine ⟨f.symm,fun x ↦ ?_,fun b x ↦ ?_⟩
  · apply f.injective
    rw [← hf,f.apply_symm_apply,f.apply_symm_apply]
  · apply f.injective
    rw [← hg,f.apply_symm_apply,f.apply_symm_apply]

theorem Related.trans {Z : Type*} [AddCommGroup Z] [Module ℂ Z]
    {U : Module.End ℂ Z} {B : Sides Z} (h : Related C D T N)
    (k : Related D B N U) : Related C B T U := by
  obtain ⟨f,hf,hg⟩ := h
  obtain ⟨e,he,ek⟩ := k
  exact ⟨f.trans e,fun x ↦ (he _).trans (congrArg e (hf x)),
    fun b x ↦ (ek b _).trans (congrArg e (hg b x))⟩

structure Matrix (C : Sides V) (μ : YoungDiagram) where
  op : Module.End ℂ V
  odd : Reverses C op
  shape : HasColumns op μ.colLens

def conjugacy (C : Sides V) (μ : YoungDiagram) : Setoid (Matrix C μ) where
  r x y := Related C C x.op y.op
  iseqv := ⟨fun _ ↦ .refl C _,Related.symm,Related.trans⟩

abbrev Orbits (C : Sides V) (μ : YoungDiagram) := Quotient (conjugacy C μ)

def Matrix.orbit (x : Matrix C μ) : Orbits C μ := Quotient.mk _ x

variable [FiniteDimensional ℂ V]

theorem Matrix.exists_label (x : Matrix C μ) :
    ∃ o : SignFixed μ (signature C), Label C x.op o.val.val := by
  let E := TypeA.signed μ (fun _ ↦ ⟨0,Nat.succ_pos _⟩)
  have he : HasColumns x.op E.val.cols := by rw [E.property]; exact x.shape
  obtain ⟨F,⟨hF,h⟩,_⟩ := read x.odd he
  exact ⟨⟨⟨F,hF.trans E.property⟩,h.sig⟩,h⟩

def Matrix.label (x : Matrix C μ) := x.exists_label.choose

theorem Matrix.read (x : Matrix C μ) : Label C x.op x.label.val.val :=
  x.exists_label.choose_spec

theorem Matrix.relation (x y : Matrix C μ) :
    Related C C x.op y.op ↔ x.label = y.label := by
  rw [classified x.read y.read (x.label.val.property.trans y.label.val.property.symm)]
  exact ⟨fun h ↦ Subtype.ext (Subtype.ext h),fun h ↦ by rw [h]⟩

def label : Orbits C μ → SignFixed μ (signature C) :=
  Quotient.lift Matrix.label (fun x y ↦ (x.relation y).mp)

theorem label_bijective (C : Sides V) (μ : YoungDiagram) :
    Function.Bijective (label (C := C) (μ := μ)) := by
  constructor
  · intro x y
    induction x using Quotient.inductionOn with
    | h x =>
      induction y using Quotient.inductionOn with
      | h y => exact fun h ↦ Quotient.sound ((x.relation y).mpr h)
  · intro o
    obtain ⟨T,h⟩ := fixed C o.property
    let x : Matrix C μ := ⟨T,h.odd,by rw [← o.val.property]; exact h.shape⟩
    refine ⟨x.orbit,Subtype.ext (Subtype.ext ?_)⟩
    exact x.read.unique h (x.label.val.property.trans o.val.property.symm) rfl

def classify (C : Sides V) (μ : YoungDiagram) :
    Orbits C μ ≃ SignFixed μ (signature C) :=
  Equiv.ofBijective label (label_bijective C μ)

def realClasses (C : Sides V) (μ : YoungDiagram) (A : Family) :
    Orbits C μ ≃ Representative.Orbits (A.Q (signature C)) μ :=
  (classify C μ).trans (A.signedOrbits μ _).symm

theorem count (C : Sides V) (hs : xs.SortedGE) (hp : ∀ k ∈ xs, 0 < k)
    (hg : TypeA.Good cv xs) :
    Nat.card (Orbits C (diagram xs hs)) = unitaryCount cv xs (signature C) :=
  (Nat.card_congr (realClasses C _ Family.standard)).trans
    (Family.standard.count hs hp hg _)

end BMSZ.TypeA.Induction.Graded
