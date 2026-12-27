import CombUnipotent.CrossAction.CanonicalCharacter
import CombUnipotent.CrossAction.Ordinary

/-! # Counting Proposition 6.14 from normalized Hecke moves instead of transition matrices -/

noncomputable section

namespace BMSZ.Counting.CrossAction
open Module Finset
open scoped Classical TensorProduct LaurentPolynomial

namespace Canonical

variable {A B C V W X : Type} [Fintype A] [Fintype B] [Fintype C]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup X] [Module ℂ X] {b : Table A} {g : Table B} {t : Table C}
    {s s' : Basis A ℂ V} {r r' : Basis B ℂ W} {p p' : Basis C ℂ X}
variable {G I : Type} [Group G] {m : A × B ↪ C}
    {ρ : Representation ℂ G (V ⊗[ℂ] W)} {σ : Representation ℂ G X}

def Specializes {U Z : Type} [AddCommGroup Z] [Module ℂ Z] (u : Basis U ℂ Z)
    (ρ : Representation ℂ G Z) (e : I → G) (H : I → U → U → Ring)
    (v : Ring →+* ℂ) (α β : I → ℂ) : Prop :=
  ∀ k i j, u.repr (ρ (e k) (u i)) j =
    α k * v (H k i j) + β k * v (Table.seed i j)

/-- Standard generators can have either sign convention.
The affine change of the Hecke operator must be the same on the
two sides. All other representation-theoretic inputs are local to
one of the three individual bar modules. -/
structure Test (I : Type) (m : A × B ↪ C) (b : Table A) (g : Table B) (t : Table C)
    (s s' : Basis A ℂ V) (r r' : Basis B ℂ W) (p p' : Basis C ℂ X)
    (ρ : Representation ℂ G (V ⊗[ℂ] W)) (σ : Representation ℂ G X) where
  bad : Realizes b s s'
  good : Realizes g r r'
  target : Realizes t p p'
  moves : Moves I m (b.tensor g) t
  e : I → G
  generates : Subgroup.closure (Set.range e) = ⊤
  value : Ring →+* ℂ
  α : I → ℂ
  β : I → ℂ
  source : Specializes (s.tensorProduct r) ρ e moves.H value α β
  full : Specializes p σ e moves.K value α β

namespace Test
variable (d : Test I m b g t s s' r r' p p' ρ σ)

include d in
theorem standard (k : I) (i : A × B) :
    Column (s.tensorProduct r) p m
      (ρ (d.e k) (s.tensorProduct r i)) (σ (d.e k) (p (m i))) := by
  have h := d.moves.columns k i
  constructor
  · intro j
    rw [d.source,d.full,← h,← place_seed,placed,placed]
  intro j hj
  rw [d.full,← h,← place_seed,off _ _ hj,off _ _ hj,map_zero,mul_zero,mul_zero,add_zero]

def klv : KLV ρ σ (s.tensorProduct r) (s'.tensorProduct r') p p' m where
  gens := Set.range d.e
  generates := d.generates
  standard _ h i := by
    obtain ⟨k,rfl⟩ := h
    exact d.standard k i
  transition := basal_column d.bad d.good d.target d.moves.preserves

theorem prop_6_14 :
    Function.Injective (d.klv.map m.injective) ∧
    (∀ i, d.klv.map m.injective ((s.tensorProduct r) i) = p (m i)) ∧
    ∀ i, d.klv.map m.injective ((s'.tensorProduct r') i) = p' (m i) :=
  d.klv.prop_6_14 m.injective

end Test

end Canonical

end BMSZ.Counting.CrossAction
