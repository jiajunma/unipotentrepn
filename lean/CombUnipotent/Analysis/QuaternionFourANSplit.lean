import CombUnipotent.Analysis.QuaternionFourANShape

/-! # Topological Iwasawa decomposition in the doubled quaternionic skew space -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.QFour.AN
open Real Witt Topology BMSZ.Analysis.Positive

theorem compact_trivial {g : G} (hg : g ∈ B) (hk : g ∈ K) : g = 1 := by
  obtain ⟨r,s,q,h⟩ := hg
  let k : K := ⟨g,hk⟩
  have h₁ : firstSq g = 1 := ((datum.mem_K _).mp hk E E).trans dot_E
  have h₂ : areaSq g = 1 := compact_area k
  have h₃ : spaceForm.h (g E) (g U) = 0 := (spaceForm.compact k E U).trans orth
  have hr : r = 1 := by rw [← h.read.1,first,h₁,sqrt_one]
  have hs : s = 1 := by rw [← h.read.2.1,second,h₂,first,h₁,sqrt_one,div_one]
  have he : act g E = E := h.line.trans (by rw [hr,one_smul])
  rw [h.line,hr,one_smul] at h₃
  have hu : act g U = U := h.plane.trans (by
    rw [← h.read.2.2,extra,h₃,spaceForm.R_zero,hs,one_smul,zero_add])
  apply basis_ext he hu
  · change act g F = F
    have h : act g (J E) = J (act g E) := act_J k E
    rw [he,J_E,map_neg,neg_inj] at h
    exact h
  · change act g V = V
    have h : act g (J U) = J (act g U) := act_J k U
    rw [hu,J_U,map_neg,neg_inj] at h
    exact h

theorem first_pos (g : G) : 0 < first g := sqrt_pos.mpr (first_positive _)
theorem second_pos (g : G) : 0 < second g :=
  div_pos (sqrt_pos.mpr (area_positive _)) (first_pos _)

theorem eval_cont (x : Space) : Continuous (fun g : G ↦ act g x) :=
  act_cont.comp (continuous_id'.prodMk (continuous_const (y := x)))

theorem first_cont : Continuous first := (datum.energy_cont.comp (eval_cont E)).sqrt

theorem second_cont : Continuous second := by
  have hn : Continuous size := by unfold size; fun_prop
  have he : Continuous (fun p : Space × Space ↦ form p.1 p.2) := by
    unfold form pair mul adj
    fun_prop
  have h₁ : Continuous firstSq := datum.energy_cont.comp (eval_cont E)
  have h₂ : Continuous secondSq := datum.energy_cont.comp (eval_cont U)
  have h₃ := hn.comp (he.comp ((eval_cont E).prodMk (eval_cont U)))
  have h₄ : Continuous areaSq := (h₁.mul h₂).sub h₃
  exact h₄.sqrt.div first_cont (fun x ↦ (first_pos x).ne')

theorem extra_cont : Continuous extra := by
  have h : Continuous (fun x ↦ form E x) := by unfold form pair mul adj; fun_prop
  exact h.comp (eval_cont U)

theorem closed : IsClosed (B : Set G) := by
  have hh : (B : Set G) = {g : G | act g E = first g • E} ∩
      {g : G | act g U = right (extra g) E + second g • U} := by
    ext g
    exact ⟨fun hg ↦ ⟨(shape ⟨g,hg⟩).line,(shape ⟨g,hg⟩).plane⟩,
      fun h ↦ ⟨_,_,_,first_pos g,second_pos g,h.1,h.2⟩⟩
  have hr : Continuous (fun q ↦ right q E) := by unfold right right₂ mul; fun_prop
  rw [hh]
  exact (isClosed_eq (eval_cont _) (first_cont.smul continuous_const)).inter
    (isClosed_eq (eval_cont _) ((hr.comp extra_cont).add (second_cont.smul continuous_const)))

instance : LocallyCompactSpace B := closed.locallyCompactSpace

def product (p : K × B) : G := p.2.val * p.1.val⁻¹

theorem product_cont : Continuous product :=
  (continuous_subtypeVal.comp continuous_snd).mul (continuous_subtypeVal.comp continuous_fst).inv

theorem product_bijective : Function.Bijective product := by
  constructor
  · rintro ⟨k,b⟩ ⟨l,c⟩ h
    change b.val*k.val⁻¹ = c.val*l.val⁻¹ at h
    have e : c.val⁻¹ * b.val = l.val⁻¹ * k.val := by
      rw [inv_mul_eq_iff_eq_mul,← mul_assoc,← h,inv_mul_cancel_right]
    have h₁ : c.val⁻¹ * b.val = 1 := compact_trivial
      (B.mul_mem (B.inv_mem c.property) b.property) (by
        rw [e]
        exact K.mul_mem (K.inv_mem l.property) k.property)
    have h₂ := e.symm.trans h₁
    exact Prod.ext (Subtype.ext (inv_mul_eq_one.mp h₂).symm)
      (Subtype.ext (inv_mul_eq_one.mp h₁).symm)
  · intro g
    obtain ⟨k,h⟩ := reduce g⁻¹
    exact ⟨(k⁻¹,⟨(k.val*g⁻¹)⁻¹,B.inv_mem h⟩),by
      simp only [product,Subgroup.coe_inv,mul_inv_rev,inv_inv,inv_mul_cancel_right]⟩

theorem product_closed : IsClosedMap product := by
  have hi : IsClosedMap (fun p : K × B ↦ (p.1,p.2.val)) :=
    (IsClosedEmbedding.id.prodMap closed.isClosedEmbedding_subtypeVal).isClosedMap
  intro S hS
  let T : K × G → K × G := fun p ↦ (p.1,p.2*p.1.val)
  have hT : Continuous T :=
    continuous_fst.prodMk (continuous_snd.mul (continuous_subtypeVal.comp continuous_fst))
  have eq : product '' S =
      Prod.snd '' (T ⁻¹' ((fun p : K × B ↦ (p.1,p.2.val)) '' S)) := by
    ext y
    constructor
    · rintro ⟨⟨k,b⟩,h,rfl⟩
      refine ⟨(k,product (k,b)),⟨(k,b),h,?_⟩,rfl⟩
      simp only [T,product,inv_mul_cancel_right]
    · rintro ⟨⟨k,x⟩,⟨⟨l,b⟩,h,e⟩,rfl⟩
      change (l,b.val) = (k,x*k.val) at e
      obtain ⟨rfl,he⟩ := Prod.mk.inj e
      exact ⟨(l,b),h,by simp only [product,he,mul_inv_cancel_right]⟩
  rw [eq]
  exact isClosedMap_snd_of_compactSpace _ ((hi _ hS).preimage hT)

def coordinates : ANCoordinates B K where
  split := (Equiv.ofBijective product product_bijective).toHomeomorphOfContinuousClosed
    product_cont product_closed
  mul _ _ := rfl

end BMSZ.Analysis.Principal.Model.QFour.AN
