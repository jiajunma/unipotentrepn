import CombUnipotent.Symmetric.MarkedTopPullLemmas
import CombUnipotent.Symmetric.MarkedTopPullTests

/-! # Representative independence of a bicontinuous intertwining condition -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ.Theory FiniteIrrep

variable {G H : Type} [Group G] [Group H] {A : Set (Action G)} {B : Set (Action H)}

/-- All representatives must be intertwined across the given group isomorphism. -/
def topTransport (e : G ≃* H) (P : simpleClasses A) (Q : simpleClasses B) : Prop :=
  ∀ (X : SimpleObject A) (Y : SimpleObject B), topClass X = P → topClass Y = Q →
    ∃ f : X.val.V ≃L[ℂ] Y.val.V, ∀ g v, f (X.val.act g v) = Y.val.act (e g) (f v)

variable [TopologicalSpace G] [TopologicalSpace H] [IsMulCommutative G] [IsMulCommutative H]
  (h : ClassConditions A) (k : ClassConditions B) (e : G ≃* H)
  (P : simpleClasses A) (Q : simpleClasses B)

def topCharacter (h : ClassConditions A) (P : simpleClasses A) : G →* ℂ :=
  FiniteIrrep.characterEquiv G (continuousClassEquiv h P).val

theorem topCharacter_continuous : Continuous (topCharacter h P) :=
  (continuousClassEquiv h P).property

theorem topCharacter_injective : Function.Injective (topCharacter h) :=
  fun P Q ↦ top_character_injective h P Q

theorem top_intertwiner_iff (X : SimpleObject A) (Y : SimpleObject B)
    (hx : topClass X = P) (hy : topClass Y = Q) :
    (∃ f : X.val.V ≃L[ℂ] Y.val.V, ∀ g v, f (X.val.act g v) = Y.val.act (e g) (f v)) ↔
      topCharacter h P = (topCharacter k Q).comp e.toMonoidHom := by
  have hX := underlying_action h P X hx
  have hY := underlying_action k Q Y hy
  constructor
  · rintro ⟨f, hf⟩
    exact transport_detects_scalar e X.val Y.val _ _ hX hY f X.property.2 hf
  · intro he
    letI := h.finite X
    letI := k.finite Y
    obtain ⟨f⟩ := simple_space_isomorphic X.val Y.val X.property.2 Y.property.2
    exact ⟨f, transport_of_scalar e X.val Y.val _ _ hX hY f he⟩

theorem topTransport_iff :
    topTransport e P Q ↔ topCharacter h P = (topCharacter k Q).comp e.toMonoidHom := by
  constructor
  · intro he
    have hp := top_representative P
    have hq := top_representative Q
    exact (top_intertwiner_iff h k e P Q _ _ hp hq).mp (he _ _ hp hq)
  · exact fun he X Y hx hy ↦ (top_intertwiner_iff h k e P Q X Y hx hy).mpr he

include h k in
theorem topTransport_representatives (X : SimpleObject A) (Y : SimpleObject B)
    (hx : topClass X = P) (hy : topClass Y = Q) :
    topTransport e P Q ↔
      ∃ f : X.val.V ≃L[ℂ] Y.val.V, ∀ g v, f (X.val.act g v) = Y.val.act (e g) (f v) :=
  (topTransport_iff h k e P Q).trans (top_intertwiner_iff h k e P Q X Y hx hy).symm

end BMSZ.Counting.Symmetric.Marked.Cartan
