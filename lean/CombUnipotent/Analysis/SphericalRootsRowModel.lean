import CombUnipotent.Analysis.SphericalRootsRowSubgroup

/-! # A row model obtained from actual triangular factors -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots.Block
open RootDensity Real

variable {R : Signature} {n : ℕ} {o : Order R n} {P : Simple R}
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {A : Axis G R} {K : Subgroup G}
  (D : Block o P) (E : Germ A o) (I : ANCoordinates A.B K)

def norm (P : Simple R) (g : G) := exp (-P.α (A.H (I.β g)))

theorem norm_compact (P : Simple R) (g : G) (k : K) : norm I P (g*k) = norm I P g := by
  have he : I.β (g*k) = I.β g := by
    rw [← I.reconstruct g,mul_assoc,← Subgroup.coe_mul,I.read_β,I.read_β]
  rw [norm,norm,he]

theorem norm_one (P : Simple R) : norm I P 1 = 1 := by
  have he : I.β 1 = 1 := by simpa using I.read_β 1 1
  simp [norm,he,Axis.vanishes A.N.one_mem]

include E in
theorem norm_left (h : Monotone (w o (height R))) (P : Simple R) (b : A.B) (g : G) :
    norm I P (b*g) = exp (-P.α (A.H b)) * norm I P g := by
  have he : I.β (b*g) = b * I.β g := by
    rw [← I.reconstruct g,← mul_assoc,← Subgroup.coe_mul,I.read_β,I.read_β]
  unfold norm
  rw [he,show A.H ((b * I.β g:A.B):G) = A.H b + A.H (I.β g) from (E.chart h).H_mul b (I.β g),map_add,
    neg_add,exp_add]

variable (r : K) (hr : Reflects A P r) (h : Monotone (w o (height R)))

theorem reduction_norm (hd : D.Reduction E K) (hr : Reflects A P r) (x : X P) :
    norm I P ((r:G)*D.u E x)^2 = Shell.size x := by
  obtain ⟨y,k,hk⟩ := hd r hr x
  let b : A.B := ⟨_,A.prod_mem (E.mem (D.e y)) ((-Shell.height x) • P.v)⟩
  have hb : A.H b = (-Shell.height x) • P.v := A.H_mul (E.mem _) _
  rw [norm,hk,show D.u E y * A.a _ = (b:G) from rfl,I.read_β,hb,map_smul,
    smul_eq_mul,P.coroot,neg_mul,neg_neg,mul_comm,Shell.two_height]

abbrev Fiber (K : Subgroup G) := {f : G → ℝ // ∀ g, ∀ k : K, f (g*k) = f g}

def translate (r : G) (f : Fiber K) : Fiber K :=
  ⟨fun g ↦ f.val (r⁻¹*g),fun g k ↦ by dsimp; rw [← mul_assoc,f.property]⟩

def base (P : Simple R) : Fiber K := ⟨norm I P,norm_compact I P⟩

def row (a : ℝ) (x : Coord P.m) (y : Coord P.n) (d : ℝ) : Fiber K := by
  classical
  exact if a = 1 ∧ d = ∑ i, x i ^ 2 then
    translate ((r:G)*D.u E (x,y))⁻¹ (base I P)
  else if a = 0 ∧ x = 0 ∧ y = 0 then
    ⟨fun g ↦ d * norm I P g,fun g k ↦ by dsimp; rw [norm_compact]⟩
  else
    ⟨fun _ ↦ √(a^2 + 2*(∑ i, x i ^ 2) + (∑ i, y i ^ 2) + d^2),fun _ _ ↦ rfl⟩

theorem metric (hd : D.Reduction E K) (hr : Reflects A P r)
    (a : ℝ) (x : Coord P.m) (y : Coord P.n) (d : ℝ) :
    (D.row E I r a x y d).val 1 ^ 2 =
      a^2 + 2*(∑ i, x i ^ 2) + (∑ i, y i ^ 2) + d^2 := by
  rw [row]
  split
  · rename_i ha
    rcases ha with ⟨rfl,rfl⟩
    simp only [translate,inv_inv,mul_one,base,D.reduction_norm E I r hd hr,Shell.size]
    ring
  split
  · rename_i ha
    rcases ha with ⟨rfl,rfl,rfl⟩
    simp [norm_one]
  exact Real.sq_sqrt (by positivity)

theorem trajectory (x : X P) :
    D.row E I r 1 x.1 x.2 (∑ i, x.1 i ^ 2) = translate ((r:G) * D.u E x)⁻¹ (base I P) := by
  rw [row,ite_eq_left (And.intro rfl rfl)]

variable [Small.{0} G]

def operation : D.part E K →* Function.End (Shrink.{0} (Fiber K)) where
  toFun g f := equivShrink (Fiber K) (translate g ((equivShrink (Fiber K)).symm f))
  map_one' := by
    funext f
    let e := equivShrink.{0} (Fiber K)
    change e (translate 1 (e.symm f)) = f
    rw [show translate 1 (e.symm f) = e.symm f by ext; simp [translate],e.apply_symm_apply]
  map_mul' := by
    intro a b
    funext f
    let e := equivShrink.{0} (Fiber K)
    change e (translate ((a:G)*b) (e.symm f)) = e (translate a (e.symm (e (translate b (e.symm f)))))
    rw [e.symm_apply_apply]
    simp [translate,mul_assoc]

def slice [T2Space G] (hd : D.Reduction E K) : Slice (D.factor E r hr h) where
  rankOne := D.part E K
  X := Shrink.{0} (Fiber K)
  lengthSq x := ((equivShrink (Fiber K)).symm x).val 1 ^ 2
  row a x y d := equivShrink _ (D.row E I r a x y d)
  metric a x y d := by rw [Equiv.symm_apply_apply]; exact D.metric E I r hd hr _ _ _ _
  base := equivShrink _ (base I P)
  act := D.operation E
  iso k hk x := by
    let e := equivShrink.{0} (Fiber K)
    let f := e.symm x
    change (e.symm (e (translate k f))).val 1 ^ 2 = f.val 1 ^ 2
    rw [e.symm_apply_apply]
    change f.val ((k:G)⁻¹ * 1)^2 = _
    rw [mul_one]
    exact congrArg (· ^ 2) (by simpa using f.property 1 (⟨_,K.inv_mem hk⟩ : K))
  scale b p he := by
    let e := equivShrink.{0} (Fiber K)
    change e (translate (b:G)⁻¹ (e.symm (e (base I P)))) = e (D.row E I r 0 0 0 (exp (-P.α (A.H p))))
    rw [e.symm_apply_apply]
    apply congrArg
    apply Subtype.ext
    funext g
    simp [row,translate,base,he,norm_left E I h]
  axis := D.align E I
  decomp x := by
    obtain ⟨y,k,hk⟩ := hd r hr x
    let b : A.B := ⟨_,A.prod_mem (E.mem (D.e y)) ((-Shell.height x) • P.v)⟩
    have hb : (b:G) ∈ D.part E K :=
      (D.part E K).mul_mem (D.unit_mem E y) (D.axis_mem E _)
    have he : (r:G) * D.u E x = (b:G) * k := hk
    have hh := (D.part E K).mul_mem (D.reflection_mem E hd r hr) (D.unit_mem E x)
    rw [he] at hh
    exact ⟨b,k,hb,((D.part E K).mul_mem_cancel_left hb).mp hh,he⟩
  action x g he := by
    change (g:G) = (r:G) * D.u E x at he
    let e := equivShrink.{0} (Fiber K)
    change e (translate (g:G)⁻¹ (e.symm (e (base I P)))) =
      e (D.row E I r 1 x.1 x.2 (∑ i, x.1 i^2))
    rw [e.symm_apply_apply,he]
    exact congrArg e (D.trajectory E I r x).symm


end BMSZ.Analysis.Positive.ClassicalRoots.Block
