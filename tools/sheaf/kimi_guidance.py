"""Short, reviewed Lean hints for Kimi library requests after role selection.

Keep the mathematical goal independent of these hints. A new wording changes
the outgoing prompt digest and requires review before release.
"""
from hashlib import sha256
import json


# Every entry is a complete instruction. Order by relevance within each role.
STATEMENT = (
    ("binders", "Reuse section binders exactly. Do not introduce a second copy of a "
     "group, cover, scalar field or structure instance. Keep all and only the supplied "
     "hypotheses. A variable in the surrounding section need not occur in this lemma."),
    ("scope", "Use the requested name and binder order. Check the types of projections "
     "and the direction of each map. Return only the signature and required receipt."),
)
RECEIPT = (
    ("receipt", "Keep the literal separator, one space on both sides of |, in the "
     "required final line KIMI-CHECK name | symbol. Copy the short theorem name and "
     "one symbol occurring in the signature after that name."),
)
PROOF = (
    ("application", "Apply earlier lemmas in binder order, including explicit section "
     "arguments. When rewriting a nested application, match the entire argument or "
     "leave it for rw to infer. Preserve variable names when splitting cases."),
    ("reduction", "For a definitional equality use exact or change. For a matched "
     "conditional, rewrite its test before simplifying its operands. Prefer simp only "
     "with the required lemmas over broad simp that changes both sides."),
    ("extensionality", "Use the extensionality lemma at the intended level and stop "
     "there. For linear maps apply LinearMap.ext. For finitely supported functions "
     "apply Finsupp.ext without descending into polynomial coefficients."),
)
AUGMENTATION = (
    ("matrix-carrier", "The Lie generators take inputs in matrixLie Q, while the "
     "differential takes inputs in Q.g. These carriers agree by definition. For "
     "Lie instances annotate the input as matrixLie Q before applying the generator. "
     "For the differential use Q.g. When comparing endomorphisms, make the carrier "
     "M.E explicit and use change for definitional equalities such as zero applied "
     "to a vector. Avoid relying on simp to identify the carrier projections."),
)
PAIR = (
    ("witness", "For surjectivity or an existential goal, defining a candidate with "
     "let does not supply it. Use refine ⟨a, ?_⟩ with your witness before proving "
     "the equality, then unfold the map as needed."),
    ("carrier", "A carrier defined as the complex line may still be opaque to instance "
     "search. Give scalars and numerals the type ℂ. For a vector y on that line, use "
     "(show ℂ from y) before division. Use LinearMap.toSpanSingleton ℂ E x with the "
     "carrier E explicit. Use (Submodule.mem_bot ℂ).mp for submodule membership."),
    ("actions", "For an algebra map acting by scalars, first rewrite the scalar map, "
     "then change to an equality on vectors. For an isomorphism prove compact and Lie "
     "intertwining separately, retaining the entire compact group."),
)
HECKE = (
    ("operators", "For endomorphism products use mul_apply_eq_comp or change to nested "
     "application. For the left and right comparisons supply both Coxeter systems "
     "before the isomorphism when the lemma mentions both. Distinguish an index "
     "from its inverse in a right word. Use the specified Laurent parameter. For "
     "a difference of operators, evaluate on a vector before rewriting the sum "
     "or difference. Qualify leftWord and rightWord with OAI.KLInvariance.Hecke "
     "even in change unless that namespace is open. Before induction on a linear "
     "map identity, expose both compositions acting on a vector via change. Match "
     "the last argument of the induction principle to the variable being varied."),
)
HECKE_NAMES = (
    ("project-lemmas", "A project lemma in BMSZ.Counting.Hecke that starts with "
     "cs is applied as lemmaName cs. Use dot notation only for actual declarations "
     "in the receiver's namespace. In particular write simple_sum cs i F. For "
     "a sum over a finite type use Equiv.sum_comp e F. Avoid e.sum_comp when "
     "e is a permutation, since Lean can select Equiv.Perm.sum_comp and expect "
     "an extra Finset. Pass the summand F as a function."),
)
FINITE_PREFIX = (
    ("finite-binder", "For a requested [Fintype I] or [Fintype W] inspect only the "
     "exact Lean prefix before the theorem doc comment to decide if it is in scope. "
     "A variable line inside the imported definitions describes a different file. "
     "If the exact prefix lacks the requested instance, include it in the signature. "
     "Skip it if the statement does not ask for it."),
)
GENERAL_PREFIX = (
    ("general-binder", "The statement requests no new Fintype binder. Keep the "
     "range of the statement. A finite group used in a neighboring definition "
     "does not restrict this lemma. Retain the variables in the exact prefix."),
)
IMAGE_INVOLUTION = (
    ("involution", "After introducing the set in Function.Involutive, expose the "
     "nested image by change or dsimp only before using Set.image_image. The "
     "result uses a lambda. Simplify its body using the pointwise identity before "
     "applying Set.image_id."),
)
CANCELLATION = (
    ("cancellation", "The group element in cs.simple_mul_simple_cancel_left is "
     "implicit. This overrides any example passing the element after i. Use "
     "cs.simple_mul_simple_cancel_left i or cs.simple_mul_simple_cancel_left "
     "(w := x) i. A rewrite can infer the element from the nested product."),
)
COLUMNS = (
    ("coefficients", "In this Lean version Finsupp.single_apply tests the evaluation "
     "index first. Check the orientation of the requested equality. Prefer a "
     "sequence of rw steps for Finsupp.smul_apply and AddMonoidAlgebra.coeff_smul_apply "
     "before zsmul_eq_mul. For h an additive hom use map_zsmul h n f with integer n "
     "before vector f. A zero finitely supported function may still need "
     "Finsupp.zero_apply after rewriting a coefficient."),
)
COORDINATES = (
    ("coordinates", "For a sum of finitely supported functions use Finsupp.finsetSum_apply "
     "with that capitalization. Pi.basisFun_repr has four explicit arguments in order, "
     "the ring, the index type, the vector and the index. Use simp only [Pi.basisFun_repr] "
     "if its arguments are determined by the goal. These pinned API facts override "
     "abbreviated or older spellings in the mathematical outline."),
)
CONJ_CAST = (
    ("conjugate_cast", "Complex.add_conj z gives z + conj z = ↑(2 * z.re), "
     "with a real product inside the cast. Rewrite by Complex.add_conj first. "
     "Use push_cast or Complex.ofReal_mul and Complex.ofReal_ofNat before ring. "
     "The product of the casts is not definitionally the cast of the product."),
)
SUBGROUP_MEASURE = (
    ("subgroup_measure", "On a Borel subgroup K use continuous_subtype_val.measurable "
     "for the inclusion. MeasurableMul₂ K requires joint measurability on the "
     "product measurable space. Check SecondCountableTopology on the ambient "
     "topological group or the subgroup, or an explicit MeasurableMul₂ instance. "
     "Compactness alone does not supply this instance. For K : Subgroup G "
     "and a second countable G, if instance search stalls use "
     "inferInstanceAs (SecondCountableTopology ↥(K : Set G)) to supply "
     "SecondCountableTopology K."),
)
MEASURE_COMPOSITION = (
    ("measure_composition", "For a measurable composite involving a continuous linear "
     "map, first state continuity on the exact function in the goal. For example, "
     "use have hc : Continuous (fun y => C.symm y) := ... and then "
     "h.measurable.comp hc.measurable when h preserves measure. Expose the "
     "composition with change. Keep the given measurable spaces throughout. "
     "For IsOpen.measure_pos, check the measure argument before the nonempty "
     "witness."),
)
MATRIX_EVALUATION = (
    ("matrix_evaluation", "For an identity matrix acting inside a finite sum, "
     "use Finset.sum_eq_single at the designated index and Matrix.one_apply "
     "at both the diagonal and off-diagonal entries. For equality inside a "
     "linear isometry, use rw with the full evaluation arguments or apply "
     "congrArg to that outer isometry. Keep it on both sides."),
)
SUBMODULE_SUPREMUM = (
    ("submodule_supremum", "For containment of a sum of submodules use iSup_le "
     "on each summand. For elimination Submodule.iSup_induction takes the "
     "family as the first explicit argument and (motive := fun r => ...), "
     "then the membership proof, mem i x hx, zero and add x y hx hy. "
     "Avoid induction h using the bare theorem and the parameter s."),
)
PAIR_PROJECTIONS = (
    ("pair_projections", "When reconstructing an element from a pair, reduce "
     "the projections first with change or dsimp only. "
     "For t + (x - t), commute the outer sum and use sub_add_cancel."),
)
APPLIED_FUNCTION = (
    ("applied_function", "When a rewrite cannot find a term inside an applied "
     "lambda, expose the application first. Use change with the evaluated "
     "expression or dsimp only before rewriting. Retain the chosen dependent "
     "indices and instances."),
)
CONTINUOUS_SUM = (
    ("finite_continuity", "Use continuous_finsetSum s with an explicit finite set and "
     "a proof of continuity at each index in s. For a full sum take Finset.univ. "
     "Use ∑ i ∈ s, f i. The pinned library uses a capital S in the lemma name."),
)
NORM_EXPANSION = (
    ("norm_expansion", "norm_add_sq (𝕜 := ℂ) x y gives ‖x‖ ^ 2 + "
     "2 * RCLike.re (inner ℂ x y) + ‖y‖ ^ 2 in this order. Keep the middle term "
     "when using change. After simplifying the real part and unit norms, collect "
     "the two scalar terms by ring or linarith."),
)
MONOID_MOTIVE = (
    ("monoid_motive", "Use induction a using MonoidAlgebra.induction_on with cases "
     "of, add and smul. Leave the motive free for this tactic. For an explicit "
     "motive use the theorem directly with refine and "
     "(motive := fun t : MonoidAlgebra ℂ G => ...), replacing a by t. "
     "The argument names P and p are invalid. For a subrepresentation, the "
     "subtype is an intertwiner and its induced module map respects scalars."),
)
ORDERED_TERMS = (
    ("ordered_add", "With h proving a ≤ b use add_le_add h le_rfl for "
     "a + c ≤ b + c, or add_le_add le_rfl h for c + a ≤ c + b. "
     "Read the changed summand in the goal before selecting the lemma. "
     "For real inequalities you can also expand add_mul and use linarith "
     "after multiplying the required inequalities by nonnegative factors."),
)
STEP_NORM = (
    ("step_norm", "For a lower bound on the perturbed norm use norm_sub_le "
     "on (v + t • D v) and t • D v. Prove (v + t • D v) - t • D v = v "
     "as a separate vector equality using module when it is imported, "
     "then rewrite just that expression inside the norm."),
)
MIXED_BINDERS = (
    ("typed_quantifiers", "For adjacent quantified variables of different types use "
     "a separate parenthesized binder for each type, as in "
     "∀ (s : ℂ) (r : MonoidAlgebra ℂ G), ... . Check the commas after the "
     "entire binder list when writing local claims."),
)
KERNEL_VALUE = (
    ("kernel_value", "For membership in a linear kernel use LinearMap.mem_ker.mpr. "
     "For a range witness, reduce the applied lambda with change to expose "
     "the map on the difference. Then use map_sub with the actual map and "
     "its two arguments. Check the direction of the witness equality."),
)
COMPACT_SCALARS = (
    ("compact_scalars", "The imported compactTestNorm_smul uses CompleteSpace V. "
     "Check that the instance is in scope before applying it. Keep the given "
     "assumptions fixed. When it is missing, work with the actual supremum "
     "and its bound, or report the missing instance."),
)
FIXED_COLUMN = (
    ("fixed_column", "After rewriting the specified actions on the vector, "
     "the definition of matrixColumnAction can match a fixed orbit identity "
     "by definitional equality. Check its direction and try exact with the "
     "specialized identity before simplifying sums."),
)
MATRIX_BOREL = (
    ("matrix_borel", "For a Borel real subspace X of Matrix κ κ ℂ with finite "
     "indices, prove SecondCountableTopology (Matrix κ κ ℂ) by change "
     "SecondCountableTopology (κ → κ → ℂ) followed by infer_instance. Install "
     "this ambient instance with letI. For the submodule X use "
     "inferInstanceAs (SecondCountableTopology ↥(X : Set (Matrix κ κ ℂ))). "
     "With that local instance, continuous addition is measurable. Use "
     "radical_subspace_addition X if imported. Keep both Borel structures and "
     "the given measures."),
)
REAL_CONSTANT = (
    ("fixed_real_scalar", "For a continuous matrix function h and fixed real "
     "scalar c, use h.const_smul (c : ℝ). For example, take the continuous "
     "difference first and use .const_smul ((2 : ℝ)⁻¹). The untyped expression "
     "continuous_const.smul can leave the scalar type unresolved. Give a "
     "constant matrix function its domain and matrix codomain."),
)
SCALED_OPERATOR = (
    ("scaled_operator", "A scalar times a continuous linear map acts pointwise "
     "by definition. Use change to display (c • L) w as c • (L w), or prove "
     "the evaluation equality by rfl. ContinuousLinearMap.smul_apply is not "
     "available here. In a fixed space use Submodule.starProjection_apply_mem "
     "(realFixedSpace R) x with both the submodule and the vector."),
)
ALGEBRA_BASIS = (
    ("algebra_basis", "The standard group algebra basis is MonoidAlgebra.basis G ℂ "
     "with the group first. Use MonoidAlgebra.basis_apply ℂ g to read a basis "
     "vector as MonoidAlgebra.single g (1 : ℂ)."),
)
GRAM_COMPOSITION = (
    ("gram_composition", "For a varying rectangular matrix D, both factors in "
     "(D g)ᴴ * D g vary. The Gram matrix is square on the column index. "
     "Given continuity hi of inversion at this value and hg for the whole "
     "Gram function at g, use hi.comp_of_eq hg rfl. This lets Lean infer "
     "the inner function from hg before checking the point of composition."),
)

GROUP_INVERSE = (
    ("group_inverse", "With the Matrix namespace open, qualify _root_.mul_inv_rev for "
     "inversion of a product of group elements. In R ((g * h)⁻¹) the inverse is in "
     "the group. Matrix.mul_inv_rev is the separate square-matrix identity."),
)

PRODUCT_SUM = (
    ("product_sum", "Instantiate Fintype.sum_prod_type with the function on pairs. "
     "To reindex using e : C × H ≃ G, start with e.sum_comp w and expand the sum "
     "on the product by Fintype.sum_prod_type. Avoid a backward rewrite with an "
     "unspecified function on pairs."),
)

POSITIVE_DIVISION = (
    ("positive_division", "For real quotients with hb : 0 < b and hd : 0 < d, "
     "div_le_div_iff₀ hb hd rewrites a / b ≤ c / d to a * d ≤ c * b. "
     "For one positive denominator use div_le_iff₀ hb or le_div_iff₀ hb. "
     "Keep the subscript zero in this Mathlib version. Check positivity first."),
)
COLUMN_ZERO = (
    ("zero_finrank", "If all intertwiners vanish, any two agree by transitivity "
     "through zero. Supply a local Subsingleton instance on the intertwiner "
     "space and use Module.finrank_eq_zero_of_subsingleton ℂ _. "
     "Module.finrank_pos_iff requires a finite module."),
)
AMBIENT_ACTION = (
    ("ambient_action", "For a quotient of a subrepresentation keep its ambient "
     "module and the two subrepresentations explicit. Restrict a linear "
     "map with M.comp V.toSubmodule.subtype in the generic lemma. For a "
     "coherent family use (Y := ↥(Coh (P.system c.χ lam))) before V. "
     "A nested submodule can fail to synthesize its induced additive group."),
)
INTERTWINER_ZERO = (
    ("intertwiner_zero", "To exclude a zero range when the goal is surjectivity "
     "first use exfalso, then apply nonvanishing. Use extensionality and "
     "explicit evaluation of the underlying linear map at the vector. A bare "
     "rewrite may leave the zero intertwiner applied to a point."),
)
MATRIX_ENTRIES = (
    ("matrix_entries", "For an equality of matrix entries first obtain the "
     "identity of whole matrices using the group product. Evaluate it by "
     "congrArg (fun M : Matrix κ κ ℂ => M i j). Check the orientation of "
     "the eventual equality before using it."),
)
PATH_BINDERS = (
    ("path_binders", "Keep the scaled derivative estimate distinct from the "
     "derivative along a path. When a later argument shadows a local name, "
     "use the expected type to select the earlier hypothesis by assumption."),
)
ALGEBRA_SUMS = (
    ("algebra_sums", "Use ∑ x ∈ s, f x for a finite sum over s on this "
     "toolchain. The old binder with the word in is rejected. After "
     "rewriting a singleton pushforward, reduce K.subtype h to h.val by "
     "change or finish the definitional equality with rfl. A group "
     "algebra element has a .coeff projection to finitely supported functions."),
)
COLUMN_STABILITY = (
    ("column_stability", "A subrepresentation S preserves membership by "
     "S.apply_mem_toSubmodule g hx. Pass the element g, then the original "
     "membership hx. Use S.toSubmodule.smul_mem for the scalar operation."),
)
FILTER_COMPOSITES = (
    ("filter_composites", "Under Tendsto, use Function.comp_def or change "
     "the entire composite to the desired lambda. Function.comp_apply "
     "requires an actual argument. Give a punctured limit an explicit "
     "type before composing so nhdsWithin_le_nhds sees the set."),
)
SUBMODULE_ACTION = (
    ("submodule_action", "For a lemma on a representation of a general "
     "space, give the carrier X as the subtype of the actual submodule "
     "before Lean compares the dual actions. If Lean unfolds the whole "
     "column, specify the inherited Submodule.addCommGroup for this same "
     "submodule. Check the order of implicit arguments first."),
)
CONTINUITY_BASE = (
    ("continuity_base", "Lean may infer the constant 0 as a function from "
     "hp.comp when hp is ContinuousAt p 0. Prefer hp.comp_of_eq with the "
     "inner continuity and rfl, or specify the inner map using (f := Prod.fst). "
     "For filters use Tendsto.comp with the inner map and its limit explicit."),
)
COHERENT_BASES = (
    ("coherent_bases", "For two bases on a submodule, determine their "
     "common carrier before unifying the additive and module projections. "
     "Supply (X := ↥(Coh (P.system c.χ lam))) to a generic coefficient "
     "lemma in this coherent family when that is the displayed carrier."),
)
RESTRICTED_TYPE = (
    ("restricted_type", "A restriction U.comp H.subtype can elaborate to "
     "a MonoidHom. Use Representation.IntertwiningMap (U.comp H.subtype) "
     "B with both representations explicit. For the contragredient use "
     "change at a point to show evaluation on the inverse action before "
     "simplifying compositions."),
)
DYADIC_SCALAR = (
    ("dyadic_scalar", "When changing from real to complex scales, first "
     "prove the equality of the cast of an inverse power with the inverse "
     "power in ℂ using norm_cast. Rewrite only that scalar. For reindexed "
     "Tendsto use the composition directly without simplifying filters."),
)
INDEXED_TAIL = (
    ("indexed_tail", "Copy all quantifiers after N ≤ i, including the "
     "vector binder. Keep i as the original tail index. Only replace an "
     "index by n i where the statement explicitly does so."),
)
BASIS_PAIR = (
    ("basis_pair", "With two mapped basis vectors at distinct indices, use "
     "simp only [Module.Basis.map_apply, OrthonormalBasis.coe_toBasis] "
     "to expose both images before rewriting an inverse. In a proof of "
     "injectivity of F.comp L put the outer injection first, hF.comp hL."),
)
BASIS_INDEX = (
    ("basis_index", "Copy the explicit (κ : Type) and its instances when "
     "the requested theorem binds them, despite any implicit section "
     "variables with the same names."),
)
CARTAN_EVALUATION = (
    ("cartan_evaluation", "State the exact evaluated expression with change "
     "before rewriting. For symmetricCovector expose K.form on the two "
     "underlying vectors. For an inverse subgroup element first name the "
     "equality on weights with the same coercions as the goal."),
)
DUAL_MAP = (
    ("dual_map", "Fix the two representation parameters explicitly in "
     "Representation.Equiv.mk. Prove the equality of composed linear maps "
     "at that type, then use LinearMap.ext at the vector. Keep the "
     "equivalence attached to its specified underlying linear map."),
)
QUOTIENT_PARAMETERS = (
    ("quotient_parameters", "For cell_quotient_ambient bind the integral group G, "
     "the ambient carrier X and the source carrier Z explicitly. Fix A, V and "
     "N by named arguments before giving the intertwiner. The quotient is "
     "definitionally N.quotient after unfolding cellRightQuotient and "
     "cellRightFactor. Use exact on the fully specified application. "
     "Keep the source representation and the ambient representation distinct."),
)
QUOTIENT_MAP = (
    ("quotient_map", "For a quotient intertwiner, give the structure a type "
     "in a separate let binding and align toLinearMap and isIntertwining' "
     "vertically. For a finite group in characteristic zero use Nat.card_pos, "
     "then Nat.cast_ne_zero.mpr on the resulting nonzero cardinal. "
     "An imported namespace may be needed for a specialized cardinal lemma."),
)
DOMAIN_LIMIT = (
    ("domain_limit", "To replace a scalar action inside the lambda of a Tendsto "
     "statement, use simp only with the pointwise identity in the chosen "
     "direction or apply a pointwise congruence. A top-level rw may miss "
     "the occurrence under the binder."),
)
DOMAIN_BINDERS = (
    ("domain_binders", "Repeat each binder specified by the requested "
     "interface, including (W : Type) and its two instances when present, "
     "even if section variables with those names are already in scope."),
)
FRAME_COORDINATE = (
    ("frame_coordinate", "Use Module.Basis.coord_apply or b.coord_apply, "
     "not the unqualified Basis.coord_apply. Comparing the two real trace "
     "coordinates needs realFrameEntry and radicalCoordinate unfolded together. "
     "After evaluating the equality of linear maps with LinearMap.congr_fun, "
     "try exact before simp. Unfolding just one side can make simpa fail."),
)
COHERENT_CARRIER = (
    ("coherent_carrier", "When applying a representation lemma to "
     "rightAction P c lam, give its carrier explicitly, e.g. "
     "(Y := ↥(Coh (P.system c.χ lam))) for the codomain of right_dual_split. "
     "The instance for i ≠ 0 can otherwise be stuck. Use "
     "Representation.IntertwiningMap.isIntertwining A B q g x "
     "with both representation arguments."),
)
UNITARY_TRANSLATE = (
    ("unitary_translate", "Use Finset.smul_sum and map_sum. Inside sum_congr, "
     "rewrite just the chosen pair of scalars with rw [smul_comm a b]. "
     "Using smul_comm as a general simp rule can loop. To simplify T 1 x "
     "for a group action by linear isometry equivalences, apply congrArg "
     "(fun L => L x) to map_one T with the type of L given, then use rfl."),
)
SUBGROUP_ELEMENT = (
    ("subgroup_element", "Subgroup.mem_top takes the element explicitly. "
     "For g⁻¹ ∈ (⊤ : Subgroup G), use exact Subgroup.mem_top (g⁻¹). "
     "A bare Subgroup.mem_top leaves the Group argument unsolved. "
     "Keep the subgroup element and its value separate when applying "
     "an intertwiner."),
)
DUAL_EVALUATION = (
    ("dual_evaluation", "In the of case of MonoidAlgebra.induction_on, "
     "use Representation.asAlgebraHom_of for MonoidAlgebra.of. To use "
     "Representation.asAlgebraHom_single_one, first change both sides "
     "including the argument of the algebra homomorphism to "
     "MonoidAlgebra.single g 1. A placeholder for the right side keeps "
     "the old of expression."),
)
MATRIX_POWER = (
    ("matrix_power", "LinearMap.toMatrix_pow is oriented from the power "
     "of a matrix to the matrix of a power. For (LinearMap.toMatrix e e f) ^ r "
     "use rw [LinearMap.toMatrix_pow]. The trace identity in the other "
     "direction is (LinearMap.trace_eq_matrix_trace ℂ e (f ^ r)).symm."),
)
COMPACT_INTEGRAL = (
    ("integral_substitution", "Use the pointwise determinant equality under "
     "the integral with simpa only [hdet] using (D.jac g f hf). If you "
     "use integral_congr_ae and introduce t, both sides may still be "
     "applied lambdas. Run dsimp only or change to the evaluated products "
     "before a pointwise rw. A function equality from funext also works."),
)
COLUMN_TYPE = (
    ("column_type", "When applying support_other to a rankColumn, give "
     "the underlying submodule as the explicit type argument (X := ...). "
     "Use the given IsSimpleOrder (Subrepresentation ...) directly. "
     "If the carrier or an additive instance remains ambiguous, name the "
     "representation and its carrier in a typed let binding."),
)
PRODUCT_BOREL = (
    ("product_borel", "Keep all three arguments of Matrix κ κ ℂ. Use the given "
     "Borel structures on X and Z. For second countability in each factor "
     "use radical_subspace_second_countable when imported. The product topology "
     "and the one projected from the product norm are definitionally equal. "
     "Give the map its exact type when proving measurability on the product."),
)
COLUMN_MEMBERSHIP = (
    ("column_membership", "For a subrepresentation S, membership x ∈ S and "
     "x ∈ S.toSubmodule are definitionally equal. After a scalar cancellation "
     "establish membership in S.toSubmodule first, then use change or exact "
     "to pass to S. A final simpa can leave distinct membership predicates."),
)
SPAN_STEPS = (
    ("span_steps", "Use induction h using Submodule.span_induction with cases "
     "mem, zero, add and smul. Avoid a named p argument to the eliminator. "
     "For a subrepresentation S, change each membership goal to membership "
     "in S.toSubmodule before applying its zero_mem, add_mem or smul_mem."),
)
WORD_SQUEEZE = (
    ("word_squeeze", "For squeeze_zero_norm the implicit real bound is a. "
     "First prove a typed limit hlim for that exact function. Use "
     "refine squeeze_zero_norm (fun n => ?_) hlim to determine the bound."),
)
WORD_CAST = (
    ("word_cast", "When passing a real limit to ℂ, keep Complex.ofReal ∘ h "
     "in the typed intermediate limit. Apply the power before simplifying "
     "Function.comp_apply, Complex.ofReal_zero and zero_pow."),
)
BASAL_STABILITY = (
    ("basal_stability", "Use the two projections of both_preserve for stability "
     "of the principal span. The calls Z.double_left P c lam u and "
     "Z.double_stable P c lam u use the two actions and the basis. If an old "
     "interface requests VermaNumbers here, check the imported declaration "
     "and report the mismatch. Keep the original hypotheses."),
)
BASAL_DISJOINT = (
    ("basal_disjoint", "For disjoint spans of subsets of one basis b, pass "
     "Set.disjoint_left.mpr to b.linearIndependent.disjoint_span_image "
     "with explicit (s := S) (t := T). This avoids reducing the concrete "
     "coordinate representation. For images use Submodule.disjoint_map "
     "with the injectivity proof and then disjointness of the source spans."),
)
BASAL_SPACE = (
    ("basal_space", "For the coherent basis give (V := Coh (P.system c.χ lam)) "
     "explicitly to basal, in_basal and basis_stable. In basis_stable pass "
     "the implicit basis and label set as (b := b) (S := S). For Preserves use "
     "(E := Coh (P.system c.χ lam)). Retain the subtype module instance."),
)
CHART_COMPOSITION = (
    ("chart_composition", "For continuity of a pair of projections composed with "
     "radicalCorrection, first give the projections explicit product domains. "
     "Use have h := hc.comp (h₁.prodMk h₂) with the inferred conclusion, "
     "then simplify only Function.comp_def in h. Keep radicalCorrection folded "
     "when matching the composite. Preserve the given resource settings."),
)
INTERTWINERS = (
    ("intertwiners", "In this Mathlib version use IntertwiningMap.isIntertwining X Y F g v "
     "with both representations explicit. The field F.isIntertwining' g gives equality "
     "of linear maps. Use IntertwiningMap.mem_ker X Y F v and "
     "IntertwiningMap.mem_range X Y F v with the same argument order. For equality of "
     "subrepresentations use mutual inclusion, or apply Subrepresentation.ext and "
     "then Submodule.ext before introducing a vector. For equality of intertwiners, "
     "Representation.IntertwiningMap.ext leaves equality of the underlying linear "
     "maps. Apply LinearMap.ext before introducing the vector. For coercions F.toLinearMap v "
     "and F v, use change or exact to expose definitional equality."),
)
MULTIPLICITIES = (
    ("multiplicities", "Use finrank_eq_one_iff_of_ne_zero' v hv at the root namespace "
     "for scalar multiples. In finite dimension finrank_zero_iff_forall_zero gives "
     "vanishing of every vector. LinearMap.finrank_le_finrank_of_injective takes the "
     "injectivity proof directly, with the map implicit."),
)
PULLBACKS = (
    ("pullback", "Field notation after MonoidHom.comp may resolve to the monoid hom "
     "namespace. Use Representation.IntertwiningMap (S.comp φ) A and "
     "Representation.dual (S.comp φ) for pullbacks of representations."),
)
SIMPLE_MODULE = (
    ("simple_module", "IsSimpleModule.nontrivial R M is a theorem with both arguments "
     "explicit. To obtain Nontrivial S.asModule, first put S.IsIrreducible in the "
     "instance context, then use IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) "
     "S.asModule. Transfer to the original space by S.asModuleEquiv if needed."),
)
RIGHT_TYPES = (
    ("right-types", "Preserve projection names literally. For a resolution S, the action "
     "at the label l is written S.action l. Keep multiplicity statements in the given "
     "order and preserve each requested finite-dimensional instance."),
)
LIMIT = 24576


def _finite_rules(text):
    # The request contains a JSON statement as well as imported examples.
    # Read the statement field without consulting the examples or an older reply.
    _, marker, body = text.partition('"statement":')
    statement = text
    if marker:
        try:
            statement, _ = json.JSONDecoder().raw_decode(body.lstrip())
        except ValueError:
            return ()
        if not isinstance(statement, str):
            return ()
    if "[Fintype " in statement:
        return FINITE_PREFIX
    if "[Fintype " in text and "no extra binders" in statement.lower():
        return GENERAL_PREFIX
    return ()


def guided(request, sensitive):
    """Return a new request. Leave room for the goal-specific diagnostic on retries."""
    if (request.get("provider") != "kimi" or not request.get("library_fragment")
            or request.get("design") or request.get("role") not in ("statement", "proof")):
        return request
    text = request["prompt"]
    if len(text.encode()) > LIMIT or sensitive.search(text):
        raise ValueError("review the original Kimi prompt")
    if request.get("guidance") is not None:
        raise ValueError("guidance already applied")
    module = request["module"]
    rules = STATEMENT if request["role"] == "statement" else PROOF
    if request["role"] == "statement" and request.get("checklist"):
        rules = RECEIPT + rules
    if (request["role"] == "statement"
            and module.startswith("CombUnipotent.CountingProof.HOne")
            and "[Fintype " in text):
        rules = _finite_rules(text) + rules
    if (request["role"] == "statement"
            and module.startswith("CombUnipotent.Unitary.UF")
            and "(W : Type) [NormedAddCommGroup W] [InnerProductSpace ℂ W]" in text):
        rules = DOMAIN_BINDERS + rules
    if (request["role"] == "statement"
            and module.startswith("CombUnipotent.LeviExtension.InducedBasis")
            and "(κ : Type)" in text):
        rules = BASIS_INDEX + rules
    if (request["role"] == "statement" and module.startswith("CombUnipotent.Unitary.UF")
            and "N ≤ i" in text and "n i" in text):
        rules = INDEXED_TAIL + rules
    if request["role"] == "proof":
        if (module.startswith("CombUnipotent.LeviExtension.Induced") and
                any(k in text for k in ("MeasurableMul₂", "OrbitModel", "orbit_slice_decomposition",
                                       "SecondCountableTopology"))):
            rules = SUBGROUP_MEASURE + rules
        if (module.startswith("CombUnipotent.LeviExtension.Induced")
                and any(k in text for k in ("MeasurePreserving", "IsOpen.measure_pos"))):
            rules = MEASURE_COMPOSITION + rules
        if (module.startswith("CombUnipotent.Unitary.UF")
                and any(k in text for k in ("Matrix.one_apply", "mixColumns", "columnEvaluate"))):
            rules = MATRIX_EVALUATION + rules
        if module.startswith("CombUnipotent.Unitary.UF"):
            if "squeeze_zero_norm" in text:
                rules = WORD_SQUEEZE + rules
            if "Complex.ofReal" in text and "Tendsto" in text and "^" in text:
                rules = WORD_CAST + rules
        if (module.startswith("CombUnipotent.LeviExtension.Induced")
                and "BorelSpace" in text and "X × Z" in text and "Matrix" in text):
            rules = PRODUCT_BOREL + rules
        if (module.startswith("CombUnipotent.LeviExtension.Induced")
                and "D.δ" in text and "∫" in text
                and ("D.jac" in text or "levi_normalized_det" in text)):
            rules = COMPACT_INTEGRAL + rules
        if (module.startswith("CombUnipotent.Unitary.")
                and "LinearMap.toMatrix" in text
                and ("toMatrix_pow" in text or "Matrix.trace" in text and "^" in text)):
            rules = MATRIX_POWER + rules
        if (module.startswith("CombUnipotent.LeviExtension.Induced")
                and "realFrameEntry" in text
                and ("radicalCoordinate" in text or "levi_frame_coordinate" in text)):
            rules = FRAME_COORDINATE + rules
        if (module.startswith("CombUnipotent.Unitary.UF")
                and ("smul_sum" in text or "frequency_domain_translate" in text)):
            rules = UNITARY_TRANSLATE + rules
        if module.startswith("CombUnipotent.JInduction.JRight"):
            if "toSubmodule" in text or "cellRightSpan" in text:
                rules = AMBIENT_ACTION + rules
            if "IntertwiningMap" in text and "≠ 0" in text:
                rules = INTERTWINER_ZERO + rules
        if (module.startswith("CombUnipotent.LeviExtension.Induced")
                and "Matrix κ κ ℂ" in text and "congr_of_eventuallyEq" in text):
            rules = MATRIX_ENTRIES + rules
        if (module.startswith("CombUnipotent.Unitary.UF")
                and "HasDerivAt" in text and "frequency_path_bound" in text):
            rules = PATH_BINDERS + rules
        if (module.startswith("CombUnipotent.JInduction.") and "rankColumn" in text
                and ("toRepresentation" in text or "Subrepresentation" in text)):
            rules = SUBMODULE_ACTION + rules
        if (module.startswith("CombUnipotent.LeviExtension.Induced")
                and ("ContinuousAt p 0" in text or "ContinuousAt.comp" in text)):
            rules = CONTINUITY_BASE + rules
        if module.startswith("CombUnipotent.JInduction."):
            if "MonoidAlgebra" in text and ("∑" in text or "mapDomain" in text):
                rules = ALGEBRA_SUMS + rules
            if "apply_mem" in text or "generated " in text or "∈ rankColumn" in text:
                rules = COLUMN_STABILITY + rules
        if (module.startswith("CombUnipotent.LeviExtension.Induced")
                and any(s in text for s in ("Tendsto p", "Tendsto.comp", "prodMk_nhds",
                                             "𝓝[≠]", "Function.comp_apply"))):
            rules = FILTER_COMPOSITES + rules
        if module.startswith("CombUnipotent.JInduction."):
            if ("rightAction" in text and ("right_dual_split" in text
                                           or "Coh (P.system" in text)):
                rules = COHERENT_CARRIER + rules
            if ("Subgroup.mem_top" in text or
                    "integralGroup" in text and "= ⊤" in text and "⁻¹" in text):
                rules = SUBGROUP_ELEMENT + rules
            if "MonoidAlgebra.induction_on" in text and "asAlgebraHom" in text:
                rules = DUAL_EVALUATION + rules
            if "rankColumn" in text and "support_other" in text:
                rules = COLUMN_TYPE + rules
            if "IntertwiningMap" in text and ("finrank_pos_iff" in text
                                              or "finrank_eq_zero_of_subsingleton" in text):
                rules = COLUMN_ZERO + rules
            if "rankColumn" in text and ("∈" in text or ".toSubmodule" in text):
                rules = COLUMN_MEMBERSHIP + rules
            if "Submodule.span" in text and "Subrepresentation" in text:
                rules = SPAN_STEPS + rules
            if "Coh (P.system c.χ lam)" in text and any(
                    k in text for k in ("basal", "Preserves", "strictSpan")):
                rules = BASAL_SPACE + rules
            if "doubleSpan" in text and any(
                    k in text for k in ("double_left", "double_stable", "both_preserve", "Preserves")):
                rules = BASAL_STABILITY + rules
            if "Disjoint" in text and "basal" in text:
                rules = BASAL_DISJOINT + rules
            if "Submodule.iSup_induction" in text:
                rules = SUBMODULE_SUPREMUM + rules
            if "∃!" in text and ".1" in text and ".2" in text and " - " in text:
                rules = PAIR_PROJECTIONS + rules
        if (module.startswith("CombUnipotent.LeviExtension.Induced")
                and "Continuous" in text and "radicalCorrection" in text):
            rules = CHART_COMPOSITION + rules
        if ("open Matrix" in text and "mul_inv_rev" in text
                and module.startswith(("CombUnipotent.Unitary.UF", "CombUnipotent.LeviExtension."))):
            rules = GROUP_INVERSE + rules
        if (module.startswith("CombUnipotent.JInduction.")
                and "MonoidAlgebra.induction_on" in text):
            rules = MONOID_MOTIVE + rules
        if module.startswith("CombUnipotent.JInduction.") and "powerColumn" in text:
            if "Set.range" in text and "fun " in text:
                rules = APPLIED_FUNCTION + rules
        if (module.startswith("CombUnipotent.LeviExtension.Induced")
                and "ContinuousAt" in text
                and any(k in text for k in ("planeProject", "ᴴ", "Gram"))):
            rules = GRAM_COMPOSITION + rules
        if (module.startswith("CombUnipotent.LeviExtension.Induced")
                and ("ContinuousSMul" in text or ("Continuous" in text and
                     any(k in text for k in ("radicalBracket", "radicalCorrection",
                                             "continuous_const.smul"))))):
            rules = REAL_CONSTANT + rules
        if (module.startswith("CombUnipotent.Unitary.UF")
                and any(k in text for k in ("ContinuousLinearMap.smul_apply",
                                           "starProjection_apply_mem", "⁻¹ • L"))):
            rules = SCALED_OPERATOR + rules
        if (module.startswith("CombUnipotent.LeviExtension.Induced")
                and "Matrix " in text
                and any(ty in text for ty in ("MeasurableAdd₂", "SecondCountableTopology"))):
            rules = MATRIX_BOREL + rules
        if module.startswith("CombUnipotent.JInduction."):
            if "MonoidAlgebra" in text and "ℂ" in text:
                rules = MIXED_BINDERS + rules
            if "LinearMap.ker" in text and ("mkQ" in text or "Set.range" in text):
                rules = KERNEL_VALUE + rules
        if module.startswith("CombUnipotent.Unitary.UF"):
            if "≤" in text and any(term in text for term in (" + ", "norm_sub_le", "add_mul")):
                rules = ORDERED_TERMS + rules
            if "rayleighStep" in text and "norm_sub_le" in text:
                rules = STEP_NORM + rules
            if "compactTestNorm_smul" in text:
                rules = COMPACT_SCALARS + rules
            if "matrixColumnAction" in text and "hilbertRead" in text:
                rules = FIXED_COLUMN + rules
        if module.startswith("CombUnipotent.JInduction.") and "MonoidAlgebra.basis" in text:
            rules = ALGEBRA_BASIS + rules
        if module.startswith("CombUnipotent.JInduction.") and "Fintype.sum_prod_type" in text:
            rules = PRODUCT_SUM + rules
        if module.startswith("CombUnipotent.Unitary.UF"):
            if "fun " in text and ("unitaryMatrixAction" in text or "matrixTest" in text):
                rules = APPLIED_FUNCTION + rules
            if "Complex.add_conj" in text or ("conj " in text and ".re" in text):
                rules = CONJ_CAST + rules
            if ("Continuous" in text and ("∑" in text or "Finset.sum" in text)):
                rules = CONTINUOUS_SUM + rules
            if "norm_add_sq" in text and ("ℂ" in text or "Complex.re" in text):
                rules = NORM_EXPANSION + rules
        if (module.startswith(("CombUnipotent.Unitary.UF", "CombUnipotent.LeviExtension.Induced"))
                and any(k in text for k in (" / ", "div_le", "le_div", "div_lt", "lt_div"))):
            rules = POSITIVE_DIVISION + rules
        if module.startswith("CombUnipotent.JInduction."):
            if "IntertwiningMap" in text or "Subrepresentation" in text:
                rules = INTERTWINERS + rules
            if ".comp " in text and ("IntertwiningMap" in text or "dual" in text):
                rules = PULLBACKS + rules
            if "asModule" in text and ("IsIrreducible" in text or "IsSimpleModule" in text):
                rules = SIMPLE_MODULE + rules
            if "finrank" in text:
                rules = MULTIPLICITIES + rules
        elif module.startswith(("CombUnipotent.AC.Seed", "CombUnipotent.AC.Augment")):
            rules = PAIR + rules
            if (module.startswith("CombUnipotent.AC.Augment") and "matrixLie Q" in text
                    and ("action.fibre" in text or "action.D" in text)):
                rules = AUGMENTATION + rules
        elif module.startswith("CombUnipotent.CountingProof.HOne"):
            rules = HECKE + rules
            if module.startswith(("CombUnipotent.CountingProof.HOneV",
                                  "CombUnipotent.CountingProof.HOneD")):
                rules = COLUMNS + rules
            if module.startswith(("CombUnipotent.CountingProof.HOneD",
                                  "CombUnipotent.CountingProof.HOneW")):
                rules = HECKE_NAMES + rules
            if module.startswith("CombUnipotent.CountingProof.HOneQ") and any(
                    s in text for s in ("Pi.basisFun", "Finsupp.finset", "d.coord")):
                rules = COORDINATES + rules
            if "simple_mul_simple_cancel_left i " in text:
                rules = CANCELLATION + rules
            if "Function.Involutive" in text and "Set.image_image" in text:
                rules = IMAGE_INVOLUTION + rules
        if module.startswith("CombUnipotent.JInduction.JRightQuot"):
            if "cell_quotient_ambient" in text and "cellRightQuotient" in text:
                rules = QUOTIENT_PARAMETERS + rules
            if "mkQ" in text or "Nat.card G" in text:
                rules = QUOTIENT_MAP + rules
        if (module.startswith("CombUnipotent.Unitary.UF")
                and "Tendsto" in text and "Complex.I •" in text):
            rules = DOMAIN_LIMIT + rules
        if (module.startswith("CombUnipotent.LeviExtension.InducedBasis")
                and ("OrthonormalBasis" in text or "levi_basis_pull" in text)):
            rules = BASIS_PAIR + rules
        if module.startswith("CombUnipotent.JInduction.JPowerDual"):
            if "symmetricCovector" in text or "R.dualElement" in text:
                rules = CARTAN_EVALUATION + rules
            if "Representation.Equiv.mk" in text:
                rules = DUAL_MAP + rules
        if (module.startswith("CombUnipotent.JInduction.JColumn")
                and "Representation.Equiv.mk" in text):
            rules = DUAL_MAP + rules
        if module.startswith("CombUnipotent.JInduction."):
            if "Z.irreducible" in text and "Z.basis" in text:
                rules = COHERENT_BASES + rules
            if ".comp H.subtype" in text or ".dual.comp" in text:
                rules = RESTRICTED_TYPE + rules
        if (module.startswith("CombUnipotent.Unitary.UF") and "Complex.I •" in text
                and ("dyadic_mesh" in text or "(2 : ℝ)" in text)):
            rules = DYADIC_SCALAR + rules
    if (module.startswith("CombUnipotent.CountingProof.HOneF") and
            "Resolution " in text and "S.action" in text):
        rules = RIGHT_TYPES + rules
    limit = LIMIT - (4608 if request.get("previous_attempt") else 0)
    extra = ""
    labels = []
    for name, rule in rules:
        line = f"Lean guidance [{name}] {rule}\n"
        if len((extra + line + text).encode()) <= limit:
            extra += line
            labels.append(name)
    if not extra:
        return request
    prompt = extra + text
    if sensitive.search(prompt):
        raise ValueError("review the additional Kimi instructions")
    return dict(request, prompt=prompt, prompt_sha=sha256(prompt.encode()).hexdigest(),
                guidance=labels, guidance_sha=sha256(extra.encode()).hexdigest())
