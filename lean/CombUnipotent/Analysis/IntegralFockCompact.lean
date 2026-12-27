import CombUnipotent.Analysis.IntegralFockSurjective

/-! # The two compact actions on the Fock symbol map -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock
open Module TensorProduct
open scoped Classical TensorProduct

variable {V W X Y : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {F : Layers V X} {T : Layers W Y}
  {ι : Type*} [Algebra (Poly W) (Pol ι)] {q : Pol ι →ₗ[ℂ] X →ₗ[ℂ] Y}

def Degree (a : Pol ι → Pol ι) : Prop :=
  ∀ d (p : Slot ι d), a p.val ∈ Slot ι d

def adapted (a : Pol ι → Pol ι) (ha : Degree a) {d : ℕ} (p : Slot ι d) :
    Slot ι d := ⟨_,ha d p⟩

def move (t : Module.End ℂ Y) (hs : ∀ n y, y ∈ T.space n → t y ∈ T.space n) :
    T.Gr →+ T.Gr :=
  let f : Module.End ℂ T.sections := {
    toFun := fun z ↦ ⟨fun n ↦ t (z.val n),by
      obtain ⟨N,hN⟩ := z.property.2
      exact ⟨fun n ↦ hs n _ (z.property.1 n),N,fun n hn ↦ by simp [hN _ hn]⟩⟩
    map_add' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ map_add _ _ _)
    map_smul' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ map_smul _ _ _) }
  (T.lower.mapQ T.lower f (fun _ hz n ↦ hs n _ (hz n))).toAddMonoidHom

theorem move_term (t : Module.End ℂ Y) (hs : ∀ n y, y ∈ T.space n → t y ∈ T.space n)
    (n : ℕ) (y : T.space n) :
    move t hs (T.term n y) = T.term n ⟨t y.val,hs n _ y.property⟩ := by
  apply congrArg T.lower.mkQ
  apply Subtype.ext
  funext m
  change t (if m = n then y.val else 0) = if m = n then t y.val else 0
  split <;> simp

namespace Raising
variable (B : Raising F q W)

theorem invariant (a : Pol ι → Pol ι) (ha : Degree a) (ha₀ : a 0 = 0)
    (hadd : ∀ p r, a (p+r) = a p+a r) (t : Module.End ℂ X)
    (ht : ∀ n x, x ∈ F.space n → t x ∈ F.space n)
    (he : ∀ p m (x : F.space m), q (a p) (t x.val) = q p x.val) :
    ∀ p z, B.pair (a p) (move t ht z) = B.pair p z := by
  apply by_terms
  · simp [ha₀]
  · intro p r x hp hr
    rw [hadd,map_add,LinearMap.add_apply,hp,hr,map_add,LinearMap.add_apply]
  · simp
  · intro p x y hx hy
    rw [map_add,map_add,hx,hy,map_add]
  intro d p m x
  rw [move_term]
  change B.pair (adapted a ha p).val _ = _
  rw [B.pair_term,B.pair_term]
  exact congrArg (B.layers.term _) (Subtype.ext (he p.val m x))

variable [Algebra (Poly V) (Pol ι)]

def target_move (a : Pol ι →ₗ[Poly V] Pol ι) (ha : Degree a)
    (t : Module.End ℂ Y) (he : ∀ p x, t (q p x) = q (a p) x) :
    B.layers.Gr →+ B.layers.Gr :=
  move (T := B.layers) t (stable F q a ha t he)

theorem equivariant (a : Pol ι →ₗ[Poly V] Pol ι) (ha : Degree a)
    (t : Module.End ℂ Y) (he : ∀ p x, t (q p x) = q (a p) x) :
    ∀ p z, B.pair (a p) z = B.target_move a ha t he (B.pair p z) := by
  apply by_terms
  · simp
  · intro p r x hp hr
    rw [map_add,map_add,LinearMap.add_apply,hp,hr,map_add,LinearMap.add_apply,map_add]
  · simp
  · intro p x y hx hy
    rw [map_add,hx,hy,map_add,map_add]
  intro d p m x
  change B.pair (adapted a ha p).val _ = _
  rw [B.pair_term,B.pair_term,target_move]
  erw [move_term (T := B.layers)]
  exact congrArg (B.layers.term _) (Subtype.ext (he p.val x.val).symm)

end Raising

theorem compact_eq {K H D : Type*} [Group K] [Group H] [Fintype D]
    [TopologicalSpace X] {P : Paths V H D} {i : K →* H} {r : H → X →L[ℂ] X}
    (hF : Layers.Good P i r F) (k : K) :
    hF.compact k = move (T := F) (r (i k)).toLinearMap (fun n ↦ hF.stable n k) := rfl

end BMSZ.Analysis.SectionTen.Moment.Fock
