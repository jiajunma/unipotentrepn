# Reading and lifting a marked orbit

[AC companion](README.md) · [#8](https://github.com/jiajunma/unipotentrepn/issues/8) · [#159](https://github.com/jiajunma/unipotentrepn/issues/159) · [#160](https://github.com/jiajunma/unipotentrepn/issues/160) · [#161](https://github.com/jiajunma/unipotentrepn/issues/161) · [#162](https://github.com/jiajunma/unipotentrepn/issues/162) · [JAMS 4.2, 8.22–8.24 and 9.1–9.4](https://doi.org/10.1090/jams/1082) · [A02 and A05](../../../../papers/BMSZ_correction.tex#L25)

The input for this chapter is an **admissible** stabilizer fibre. General fibres in (4.9) use [T1](doubling.md#t1-a-point-of-the-joint-space) directly. An ordinary sign in a diagram counts a grading dimension. A mark records a character of a component group. In particular the sign of an integer in a marked diagram and the choice between its two coordinates play different roles.

## M1. Why the marks classify the lines

Use the bottom of a chain and the normalized involution of [D1](signed.md#d1-the-sign-convention). Write $H$ for the **matrix** stabilizer of $x$, $\widetilde H$ for its prescribed preimage in the complex compact group, and $\mathfrak h$ for their common Lie algebra. An irreducible algebraic fibre is admissible if it is genuine in type $M$ and its differential at $u\in\mathfrak h$ is
$$
 \tfrac12\operatorname{tr}(\operatorname{ad}u\mid\mathfrak h)\,1 .
 \tag{M1}
$$
In type $M$ divide out the genuine character $\rho=\det_i^{1/2}$ on the **ambient** cover, including when the matrix group is trivial. In every other type put $\rho=1$. The resulting representation factors through $H$. Its differential is scalar with value $\ell(u)$ equal to the half trace in (M1) minus $d\rho(u)$.

The action on the primitive spaces in [G1](eigenflags.md#g1-a-chain-model-and-its-intrinsic-bottom-spaces) maps $H$ onto the product of their graded isometry groups. Indeed an isometry of the primitive form on each $M_d$ acts on the entire chain by the same matrix. These actions give a section. To see the kernel, assign weight $2j-d+1$ to $T^jM_d$. A commuting map from length $d$ to length $e$ sends a head to terms of degrees $l\ge\max(0,e-d)$. Each has weight increase $2l+d-e\ge |d-e|$. The only weight-preserving blocks are the primitive maps. Kernel matrices are thus $1+U$ with $U$ strictly increasing weights. For every such kernel matrix, $(1+U)^t$ given by the finite binomial series lies in the kernel for all complex $t$ since the equations hold for all nonnegative integers. Its derivative at zero is nilpotent, hence has zero adjoint trace and zero $d\rho$. The action is constant on this additive curve by translation of its zero derivative. Thus the kernel acts trivially.

The primitive factors are explicit.

* For multiplier $-1$ there is one $\mathrm{GL}$ acting on one sign and by inverse transpose on the other.
* For multiplier $+1$ there is one isometry group on each nonzero sign. They are orthogonal in $B,D$ at odd lengths and $C,M$ at even lengths. In the starred types they are symplectic.

Here are details ensuring that (M1) also controls the disconnected groups. On a diagonal torus of $\mathrm{GL}$ any algebraic action splits into integer powers, by expanding the matrix into Laurent monomials and comparing the coefficients in the group law. Scalar differential forces one weight. Permutations make its exponents equal. On an elementary additive subgroup the differential is nilpotent, as follows by differentiating its polynomial group law repeatedly. Being scalar it vanishes. Elimination thus leaves just an integral determinant power. In a symplectic factor each transvection $a\mapsto a+tB(v,a)v$ acts trivially for the same reason. These generate the group. Two nonzero vectors of nonzero pairing are matched by the transvection with direction their difference. Otherwise insert a vector pairing nontrivially with each. After matching a first vector, do the same for its companion among vectors pairing to one with that first vector. The differences are now orthogonal to the first vector and the auxiliary companion can avoid the two proper hyperplane conditions. Continue on the orthogonal complement.

On an orthogonal factor the skew generators on coordinate planes change sign by a reflection. Conjugation invariance of the scalar differential therefore forces zero. Any two reflections have the same action. Indeed join their nonisotropic defining vectors by an affine line and use the rational reflection formula away from its finitely many poles. Its represented derivative vanishes there by translation to the identity, so the rational matrix is constant. Reflections generate by matching successive orthonormal vectors. At equal norm either their difference or their sum has nonzero norm, and in the latter case one more reflection corrects the sign. Thus each nonzero orthogonal factor contributes one commuting involution. They are simultaneously diagonalizable. Irreducibility gives a line.

This proof gives an optional existence test. On each $\mathrm{GL}$ evaluate $\ell$ at the first diagonal matrix unit, acting also on the paired sign as above. These numbers must be integers. This suffices by using the corresponding determinant powers, arbitrary orthogonal determinant bits and multiplying back by $\rho$. Indeed the primitive factors and the strictly positive weight Lie subspace exhaust $\mathfrak h$, and the latter has zero $\ell$. On the other factors the preceding scalar calculations apply to $\ell$ itself by conjugation invariance, or by nilpotence of the additive generators.

On a nonempty admissible fibre give each count $m>0$ of an orthogonal factor the value $(-1)^b m$, using its determinant bit $b$ after dividing by $\rho$. Keep zero counts zero and all other counts unchanged. This proves the bijection in (9.16) with exactly the restrictions in D1. Its definition is intrinsic since the factors act on $D_d/D_{d+1}$, and changing the section only changes the lift by the kernel. Distinct marked lines are distinct simple classes, also after complexification by composition multiplicities. Forgetting the marks on this span sums their coefficients on each signed orbit. See [the geometric comparison](../../../CombUnipotent/Homogeneous/GeometricReading.lean) and [the classification](../../../CombUnipotent/Homogeneous/ClassicalAdmissible.lean).

## M2. The determinant identity and the quotient

Use $W,V,x,y,X,f,D,H_f$ of T1 at a regular descent. For $k\in\mathfrak k_W$ and $h\in\mathfrak k_V$ the infinitesimal action on $X$ is $b\mapsto hb-bk$. Denote the Lie stabilizers of $x,y$ by $\mathfrak h_x,\mathfrak h_y$ and the simultaneous Lie stabilizer of $f$ by $\mathfrak q$. There are two exact sequences of $\mathfrak q$-modules
$$
 \begin{aligned}
 0&\to\mathfrak k_D\to\mathfrak q\to\mathfrak h_x\to0,\\
 0&\to\mathfrak q\to\mathfrak k_W\oplus\mathfrak h_y
     \xrightarrow{(k,h)\mapsto hf-fk}X
     \xrightarrow{d y_f}\mathfrak p_V/\mathfrak p_D\to0 .
 \end{aligned}
$$
In the first use the extension by zero on $D$ of the differential on $W/\ker x$. For the second, the kernel assertion at $X$ follows from [J3 with $y$ fixed](regular.md#j3-simultaneous-conjugation). For the image, $b f^*$ runs through all maps vanishing on $D$, so $b f^*+f b^*$ fills the skew matrices with zero $D,D$ block. Intersect with $\mathfrak p_V$ by projecting to the polarization as in [K1](strictness.md#k1-why-excess-one-is-allowed). The partner $h$ of $k$ preserves both the image and $D$. This makes the block description equivariant. Commutation with $f$ and its adjoint verifies all intertwining identities by multiplication.

On $\mathfrak k_W,\mathfrak k_D,\mathfrak p_V,\mathfrak p_D$ the invariant trace pairing is nondegenerate. Indeed each is a simultaneous eigenspace for two commuting trace isometries on the relevant matrix algebra, negative adjoint and conjugation by $L$. A skew endomorphism of a space with this perfect symmetric pairing has trace zero. Taking traces in the sequences yields (8.14)
$$
 \operatorname{tr}_{\mathfrak h_x}\operatorname{ad} k
   +\operatorname{tr}_X(h\,\cdot-\cdot\, k)
 =\operatorname{tr}_{\mathfrak h_y}\operatorname{ad}h
 \quad ((k,h)\in\mathfrak q).
 \tag{M2}
$$
Indeed the differential on a top exterior power is trace by expansion of a determinant. Compare the [checked trace proof](../../../CombUnipotent/Analysis/IntegralMarkTraceExact.lean).

If $F_y$ is admissible, [V4](passage.md#v4-the-two-actions-and-the-principal-symbols) and (M2) give (M1) on $\mathfrak h_x$ for $F_y\otimes\zeta$ pulled back to $\mathfrak q$. In particular the differential is zero on $\mathfrak k_D$. As it is a line, its quotient by $H_f$ is zero exactly when the restriction to $H_f$ is nontrivial. Otherwise the line descends to $\widetilde H_x$ with (M1). The source deck sign cancels with the vacuum and the required target sign is supplied by the vacuum itself. This proves [Lemma 8.23](../../../CombUnipotent/Homogeneous/QuotientSurvival.lean). The equality $2d\zeta=-\operatorname{tr}_X$ is used only at the Lie algebra. The following calculation on components needs the actual characters.

## M3. Which signed orbit can occur

Write $A=(A_1,A_2,\ldots)$ for the marked **source**, $|A|$ for its componentwise absolute values and $(p',q')=\sigma(|A|)$. Write $(p,q)$ for the target signature, $c_1,c_2$ for its first two column heights. Put
$$
 d=|s'|-(|s|-c_1),\qquad
 B(A)=\sum_{j\ {\rm odd}} |A_j|+
         \sum_{j\ {\rm even}}\operatorname{swap}|A_j| .
$$
Thus $B$ counts signs at the heads, the convention of [`firstColSign`](../../../CombUnipotent/MYD.lean#L67). When lifting a chain and keeping its bottom sign, the additional sign of the enlarged signature is opposite to the old head sign. This follows by alternating along the chain. The calculations below use the actual descended shape $(c_2+d,c_3,\ldots)$.

Choose the residual sign pair $e=(a,b)$ on $D$, with sum $d$. For each choice the only possible signed output is obtained as follows.

1. Remove $e$ from $|A_1|$. Reject the choice if either count becomes negative or if $D$ fails the length-one test of D1 in the source type.
2. Increase all remaining lengths by one, keeping their bottom signs. Prepend a length-one pair $w$ so the full signature is $(p,q)$. Reject any invalid or negative pair. Equivalently
   $$
   w=(p,q)-(p',q')-\operatorname{swap}B(A)+(d,d).
   \tag{M3}
   $$
   In fact the removed one-box chains cost $e$ in the old signature and $\operatorname{swap}e$ in the increment. The sum is $(d,d)$.

Conversely this algorithm gives an actual joint point by [T1–T2](doubling.md#t2-the-bottom-rule-and-the-two-possible-kernels). The length-one total in (M3) is $c_1-c_2$. All higher lengths are prescribed by the tail, so no freedom remains. Different choices of $e$ give different length-two pairs. This also proves Lemma 9.2 by reading the same test backwards. Given a signed target $F$, the required pair is $\sigma(s')-\sigma(\operatorname{tail} F)$. Both coordinates must be nonnegative. Equalities of the two counts or evenness constraints on a residual pair follow by taking the difference of two valid signatures of the same source type.

For $B,D,C^*$ targets there is only $e=(d/2,d/2)$, since $D$ has multiplier $-1$. For $C,M,D^*$ targets take all $(a,d-a)$ with $0\le a\le d$, requiring even entries for $D^*$. Here $w$ is already balanced by (M3) since extending any odd source chain makes a balanced chain and the even source chains have balanced counts. Thus $w=((c_1-c_2)/2,(c_1-c_2)/2)$. Nonintegral parameters give zero.

## M4. Which character occurs

Use the choices of M3. For an entry $m$ of $A_1$ and the corresponding coordinate $a\ge0$ of $e$ put
$$
 \operatorname{cut}(m,a)=
 \begin{cases}
 m & a=0,\\
 m-a & 0<a\le m,\\
 \text{no term} & \text{otherwise}.
 \end{cases}
$$
Apply the two cuts, leaving higher lengths alone, to obtain $A^e$. The last alternative includes an entry with sufficient absolute value but the wrong mark. Indeed a positive cut on an orthogonal sign includes a reflection from that factor in $H_f$. The source vacuum is trivial on this factor. Its reflection acts on the fibre by the recorded sign and M2 tests precisely whether that sign is positive. A surviving mark restricts to the smaller factor, with the unique zero convention if the factor disappears. For every other type of factor the zero differential on $\mathfrak k_D$ implies triviality on the matrix part by the elementary generators in M1. For the double cover the product of the two genuine characters on the source descends first. This proves the cut rule for every regular excess.

Let $P_w$ prepend the unmarked pair $w$, shifting all previous lengths by one. Let $T$ negate both entries in lengths $2\bmod4$ and leave every other length unchanged, an involution on types $C,M$. For each surviving choice take **one** term from the following table, and add all terms.

| Target | Marked output |
|---|---|
| $B$ | $P_w T^{(p-q+1)/2} A^e$ |
| $D$ | $P_w T^{(p-q)/2} A^e$ |
| $C^*$ | $P_w A^e$ |
| $C$ | $T^{(p'-q')/2}P_w A^e$ |
| $M$ | $T^{(p'-q'+1)/2}P_w A^e$ |
| $D^*$ | $P_w A^e$ |

To prove the table, act on one target primitive factor and use the partner in T1. At target length $j>1$ this acts by the same matrix on the shortened length $j-1$ with the same bottom sign. At length one it acts trivially on the source. The partner is the identity on $D$. For an orthogonal primitive factor at length $2h$ in type $C$ or $M$, the full determinant on the $i$-eigenspace of $L$ is the $h$-th power of the primitive determinant. Each of the two possible starting signs contributes exactly $h$ boxes of positive grading. Thus an extra $\det_i^l$ on this side acts on the marks by $T^l$.

* For $B,D$, normalize the source character as in M1. To undo that normalization and multiply by its vacuum one needs $\det_i^{(p-q+1)/2}$ on $M$ and $\det_i^{(p-q)/2}$ on $C$. The target vacuum and normalization are trivial. The involution consequently acts **before** the shift.
* For $C,M$, multiply by the target vacuum and divide by its normalization. The net power is $-(p'-q')/2$ or $-(p'-q'+1)/2$, respectively. Negating the whole integer exponent does not change $T^l$. Here the involution acts **after** the shift. The $+1$ remains inside the numerator for every $B\to M$ term.
* In the starred cases no orthogonal primitive factor occurs. M1 gives a unique admissible line whenever it exists. M2 proves existence for each surviving input.

These calculations are on the actual covers. In $M$ an expression with an odd numerator divided by two before combining characters is evaluated on the same chosen root. Only after combining and removing the genuine correction can one evaluate ordinary determinant bits. This finishes the proof of [Proposition 9.4](../../../CombUnipotent/Homogeneous/Proposition94.lean), first on a generator, then by addition, including the possibility of no surviving term. The two corrected operations are recorded in [the augmentation proof](../../../CombUnipotent/MYD/TypedThetaCorrection.lean) and [the marked transfer](../../../CombUnipotent/Homogeneous/ThetaVacua.lean).

On a $B,D$ orbit the additional character $\det_{+1}^{u}\det_{-1}^{v}$ changes the two bits at length $2h+1$ by
$$
 ((h+1)u+hv,\ hu+(h+1)v)\pmod2 .
$$
Count signs on the two strings. Lengths $2h$ have no orthogonal bit. This proves (9.23) and includes the total determinant $(u,v)=(1,1)$. At a zero count ignore the bit.

## M5. Iteration and checks on the signs

Begin (4.22) on the zero orbit with the determinant for the $B^-$ seed, the genuine line for the empty metaplectic seed and the trivial character in the other cases. These are admissible since the adjoint trace of the full compact algebra is zero. At each step perform the prescribed input twist, M3–M4 and the prescribed output twist. By M2 and induction the result is a nonnegative integral combination of admissible lines, uniquely read in M1. This proves [Corollary 8.24](../../../CombUnipotent/Homogeneous/Corollary824.lean). If the auxiliary vacuum used to represent a line changes at the next step, keep the actual fibre character and change its expression by the quotient of the two vacuum characters. That quotient is trivial on the deck and factors through the matrix action, as in [`changeDatum_action`](../../../CombUnipotent/Homogeneous/VacuumDatum.lean). Reading by M1 is unchanged. This justifies iterating on marked generators without a compatibility hypothesis on auxiliary expressions.

Three checks separate errors that ranks alone can hide.

1. Take target $D$ of signature $(2,2)$ with two length-two chains, source $C$ of size four on the zero orbit. Then $A_1=(2,2)$ and $d=2$. Cutting $(1,1)$ leaves $(1,1)$ and (M3) gives $w=(0,0)$. Using half the correction would reject the valid term.
2. Take target $M$ of signature $(1,1)$ with one length-two chain, source $B$ of signature $(1,0)$ on the zero orbit, with the trivial line. Then $d=0$ and the length-two pair is $(-1,0)$. The target vacuum divided by $\rho$ is $\det_i^{-1}$. Replacing $+1$ by $-1$ in the numerator predicts $(1,0)$ instead.
3. Take target $C$ of signature $(1,1)$ with one length-two chain, source $D$ of signature $(1,1)$ on the zero orbit. The marked inputs $(1,1)$ and $(-1,-1)$ have identical ranks there. With $d=1$ both cuts survive on the first input and neither survives on the second. The total determinant exchanges the inputs. This exhibits the obstruction to descending (9.26) through (9.27) and explains the need for both tests in [E5](equality.md#e5-two-sums-in-a-single-weak-cycle-group). For signed induction the unsigned cut in (9.29) is defined on nonnegative counts directly.
