# The central trace and its diagonal exponential

[AC companion](README.md) · [#382](https://github.com/jiajunma/unipotentrepn/issues/382) · [#386](https://github.com/jiajunma/unipotentrepn/issues/386) · [JAMS (2.1), 4.6, 10.8](https://doi.org/10.1090/jams/1082) · [Matrix conventions](../../../CombUnipotent/Theory/JAMSCharacter.lean)

Here we construct a common linear functional on the central quotients. Its value on a formal exponential can be calculated at a singular infinitesimal character, including at the metaplectic parameter. Only the finite-dimensional character computation is used. We give its proof in the form needed for the argument. The variable in the following exponential series is formal.

## Z1. Central projection and the correct ideal

Let $\mathfrak g$ be $\mathfrak{gl}_m$, $\mathfrak{so}_m$ or $\mathfrak{sp}_{2n}$ over $\mathbf C$. Write $G$ for the full complex matrix group, $U$ for the enveloping algebra and $U_j$ for words of length at most $j$. Covers in the paper act on these algebras through the same matrices. We use the PBW identification of [B2](cycles.md#b2-good-filtrations-and-the-symbol-module), which applies to the general linear algebra by the same matrix argument. For an infinitesimal parameter $\lambda$ let $\chi_\lambda$ be the character of $Z(U)$ on the Verma highest line of weight $\lambda-\rho$. The upper triangular Borel and the coordinates of Z2 give the [specified left ideal and kernel](../../../CombUnipotent/Theory/JAMSCharacter.lean). The central action is scalar on that line by commutation with the Cartan and on the generated module by centrality.

There is a canonical projection
$$
 \operatorname{pr}:U\longrightarrow Z(U),\qquad
 U=Z(U)\oplus[\mathfrak g,U],
$$
where the second summand is a **linear span**. In standard coordinates the matrix Lie algebra is closed under Hermitian adjoint. On tensor powers of its Hilbert–Schmidt space the adjoint of the diagonal commutator action of $Y$ is the action of $Y^\dagger$. Transfer the inner product to $U_j$ by the orthogonal complement of the kernel of the word map from the finite direct sum of those powers. The same adjoint identity holds. Thus the orthogonal complement of the sum of images of all commutators is their common kernel, exactly $Z(U)\cap U_j$. The two summands lie in the same respective summands at the next step. This proves the assertion and its compatibility with inclusions. Moreover the projection preserves **every two-sided ideal**, by applying the same calculation inside its invariant intersection with each $U_j$. It commutes with all group conjugations by uniqueness of the decomposition, and with multiplication by a central element since both summands are preserved. These arguments are also used in [the project proof of the full-center assertion](../../../CombUnipotent/Theory/JAMSDuflo.lean).

Set
$$
 \tau_\lambda(u)=\chi_\lambda(\operatorname{pr} u).
$$
It is a trace with $\tau_\lambda(1)=1$. A letter can be moved from left to right modulo the commutator span and cyclically moving all letters gives $\tau_\lambda(ab)=\tau_\lambda(ba)$. Each value on a fixed word is polynomial in $\lambda$. In PBW order discard all positive-root letters acting first on the highest vector and then all terms of lower weight. For a central word sum the result is substitution of $\lambda-\rho$ in its pure Cartan part. In particular the degree on $U_j$ is at most $j$.

Let $Z_0=U^G$. Differentiation along the Lie algebra shows $Z_0\subseteq Z(U)$. Every central element is fixed by the connected matrix group, by the path argument of [U1](euler.md#u1-the-weight-bound) or P2. In the orthogonal case the remaining conjugation has order at most two on the center. For $J$ a proper two-sided ideal we have
$$
 \tau_\lambda(J)=0
 \quad\text{if}\quad
 \begin{cases}
 J\supseteq\ker\chi_\lambda,\quad\text{or}\\
 J\text{ is }G\text{-stable and }J\supseteq\ker(\chi_\lambda|_{Z_0}).
 \end{cases}
 \tag{Z}
$$
In the first case each $z\in J\cap Z(U)$ has value zero, since otherwise $1\in J$. In the second, the same holds first on $Z_0$. If $\gamma$ is the remaining involution, both $z+\gamma z$ and $z\gamma z$ are in $J\cap Z_0$ for $z\in J\cap Z(U)$. Their values make $\chi_\lambda(z)$ and $\chi_\lambda(\gamma z)$ two numbers of sum and product zero. Apply the ideal-preserving projection.

For completeness the sum of **all** ideals in either one of these classes is proper by (Z) and has the stated invariance when required. The first family is nonempty since the Verma annihilator is proper. Taking the intersection of its group translates supplies an ideal of the second family. Thus the sum gives the greatest proper ideal in either convention. This is the stable ideal of (2.2) for the second convention and the full-center maximal ideal for the first. It also explains why a trace made with just one extension of the invariant character can be used on the stable quotient, including a very even parameter. See [#381](https://github.com/jiajunma/unipotentrepn/issues/381) for the separate implementation.

The Lean proof of Z1 in [#617](https://github.com/jiajunma/unipotentrepn/issues/617)
gives the [projection on each PBW step](../../../CombUnipotent/Howe/CentralPieces.lean),
the [normalized trace and finite trace comparison](../../../CombUnipotent/Howe/CentralFunctional.lean),
the [full-group proof](../../../CombUnipotent/Howe/CentralStable.lean)
and the [test on painted rows](../../../CombUnipotent/Howe/CentralPaint.lean).
In particular the pairing radical equals the full-center maximal
ideal. Its intersection over all isometries equals the stable ideal.

## Z2. Roots and finite test modules

Put $r=\dim\mathfrak h$. In the linear case use diagonal entries $h_1,\ldots,h_r$. In the skew cases use these entries followed by a central zero in odd dimension and by the negatives in reverse order. The forms are antidiagonal with signs as in the matrix conventions above. Write $e_i$ for the coordinate weights.

| Algebra | Positive roots for $i<j$, and individual positive roots | $\rho_i$ |
|---|---|---:|
| $\mathfrak{gl}_r$ | $e_i-e_j$ | $(r+1)/2-i$ |
| $\mathfrak{so}_{2r+1}$ | $e_i-e_j,e_i+e_j$ and $e_i$ | $r+1/2-i$ |
| $\mathfrak{sp}_{2r}$ | $e_i-e_j,e_i+e_j$ and $2e_i$ | $r+1-i$ |
| $\mathfrak{so}_{2r}$ | $e_i-e_j,e_i+e_j$ | $r-i$ |

Indeed $E_{ij}$ has weight equal to the difference of the diagonal entries. To pass to the skew algebra take $E_{ij}-E_{ij}^*$ with the bilinear adjoint. This pairs entries reflected about the antidiagonal. On the antidiagonal itself it leaves one direction for the alternating form and zero for the symmetric form. The diagonal skew matrices are precisely $\mathfrak h$. This gives one dimension per listed root and its negative and proves the table by addition. It also gives the usual weight $\lambda-\rho$ with **one** coordinate per opposite pair. For the metaplectic identification by half the defining trace, $\tfrac12\operatorname{tr}(HH')=\sum h_i h'_i$ on this Cartan. The parameter entries used below require no extra factor of two.

For each root $\alpha$ take nonzero opposite root vectors dual for a scalar multiple of the trace form. This pairing is perfect by invariance and the matrix entries. The bracket of dual vectors is the element corresponding to $\alpha$, by testing against the Cartan. A scalar adjustment gives the triple with Cartan element $2\alpha^\sharp/(\alpha,\alpha)$ and relations $[H,E]=2E,[H,F]=-2F,[E,F]=H$. On any finite weight module the factors in $\exp E\exp(-F)\exp E$ are finite sums by the finite weight set. Conjugating the Cartan by this product gives the reflection in $\alpha$ by the three brackets, fixing the kernel of $\alpha$ and negating $H$. Thus weight multiplicities are invariant under the reflection group $W$. From the table it is the permutations, the signed permutations or the even signed permutations in type $D$. Use adjacent transpositions and the last single sign change in $B,C$ or the last two signs with a swap in $D$. For $D_1$ the group is trivial. These generators permute the positive roots other than their own simple root, which changes sign. This follows directly by interchanging the two coordinates, negating the last one or sending the last pair to its negative in reverse order.

There is a polynomially dense set of finite highest weight tests. Take integers $\delta_1\ge\cdots\ge\delta_r\ge0$ and the tensor product of $\delta_j-\delta_{j+1}$ copies of $\bigwedge^j$ of the standard space, with $\delta_{r+1}=0$. The tensor of wedges of the first $j$ coordinate vectors is a highest vector of weight $\delta$. Take the module it generates and a simple quotient retaining the highest line. The sum of proper submodules misses that line by weight decomposition, so such a quotient exists. These tests are finite, and $\lambda=\delta+\rho$ ranges over a translate of an invertible linear image of $\mathbf N^r$. This is dense by one-variable interpolation in each coordinate. The test needs no spin representations. The $r=0$ convention is the empty tensor and one point.

## Z3. The normalized alternant identity

We use the following notation for $h$ in the Cartan and $N$ the number of positive roots.
$$
 A_\nu(h)=\sum_{w\in W}\det(w)e^{\langle w\nu,h\rangle},\qquad
 \Delta(\nu)=\prod_{\alpha>0}(\alpha,\nu).
$$
Use the usual coordinate inner product on the real parameter space, extended bilinearly. It is induced by the trace form in type A and by half the defining trace in the skew cases. Factors of $\Delta$ are fixed only up to a common normalization which cancels in the quotient.

**Finite character calculation.** Let $L$ be a test of Z2, and $M_\nu$ the Verma of highest weight $\nu-\rho$. In formal weights the PBW character of $M_\nu$ is $e^{\nu-\rho}\prod_{\alpha>0}(1-e^{-\alpha})^{-1}$. The quadratic Casimir $\sum Y_iY^i$ for dual bases of the Lie algebra is central by invariance. On a highest line it has scalar $(\nu,\nu)-(\rho,\rho)$. Indeed the Cartan part gives the square of $\nu-\rho$. Each pair of opposite roots contributes the bracket of dual vectors, giving in total $2(\rho,\nu-\rho)$.

For the real parameters used in a finite test there are only finitely many possible highest parameters in subquotients of $M_\lambda$. Each is in $\lambda$ minus nonnegative sums of positive roots, on the sphere $(\nu,\nu)=(\lambda,\lambda)$ by the scalar action. This is a finite set since the roots have integer coordinates. Every nonzero subquotient has a highest vector. Select a weight of maximum value against an integral direction strictly positive on all positive roots. This maximum exists by the weight bound and discreteness of the values. Submodules and quotients split into weight spaces by interpolation on the finitely many weights in a vector. The sum of dimensions of the weight spaces at the finitely many candidate highest weights is finite by PBW and decreases for a strict passage to a submodule with nonzero quotient. It is additive, hence gives finite length. A simple highest weight factor is the unique simple quotient of its Verma, by the highest line argument. Its coefficient in that Verma is one and other highest parameters lie strictly lower. Triangular subtraction over the same finite set thus writes the test character as a finite linear combination of Verma characters with parameters on that sphere.

Multiply the test character by $D(h)=e^{\langle\rho,h\rangle}\prod_{\alpha>0}(1-e^{-\alpha(h)})$. The result is a finite alternating exponential sum. Alternation follows from the reflection computation and the list in Z2, since $D$ is a product of the corresponding differences of half-exponentials. Each exponent is $\lambda$ minus a nonnegative sum of positive roots, of squared norm $(\lambda,\lambda)$. A nonzero coefficient can be moved into the closed dominant chamber by the reflections. For example maximize against a strictly dominant vector in the finite orbit and apply each simple reflection. If the resulting exponent $\nu$ differs from $\lambda$, then
$$
 (\lambda-\nu,\lambda+\nu)>0
$$
by strict dominance of $\lambda$ and dominance of $\nu$. This contradicts equality of norms. Hence the result is $A_\lambda$ by its highest coefficient, which is one. The trivial test gives $D=A_\rho$. This argument also covers rootless Cartans by the one-term formula.

In any degree $j$ the homogeneous term of $A_\nu$ is alternating separately in $\nu$ and $h$. It vanishes identically on every reflection hyperplane in either variable, so is divisible by the product of the corresponding distinct linear factors. Thus the terms below $N$ are zero and the term in degree $N$ is a constant times $\Delta(\nu)\prod_{\alpha>0}\alpha(h)$. Evaluating at $\nu=\rho$ using $D$ determines the nonzero constant $1/\Delta(\rho)$. Taking the constant value of the quotient by $D$ gives
$$
 \dim L=\Delta(\lambda)/\Delta(\rho).
$$
For a finite test the normalized ordinary trace on $L$ equals $\tau_\lambda$. It kills commutators and takes the prescribed scalar on the center. Consequently for **every** complex $\lambda$ we have the formal identity
$$
 A_\rho(h)\,\tau_\lambda(\exp h)
    =\Delta(\rho)\,\left.\frac{A_\nu(h)}{\Delta(\nu)}\right|_{\nu=\lambda}.
 \tag{Z3}
$$
First divide coefficientwise in polynomials, then specialize. Both sides have polynomial coefficients in $\lambda$, so equality for the dense tests proves the result including singular $\lambda$. The series on the left means $\sum_{j\ge0}\tau_\lambda(h^j)/j!$ multiplied by $A_\rho$. Its initial constant before multiplication is one.

The finite character computation is formalized in
[#633](https://github.com/jiajunma/unipotentrepn/issues/633).
The [orbit support proof](../../../CombUnipotent/Howe/WeylSupport.lean)
uses the existing center theorem and triangular elimination in each
regular block. It avoids the separate sphere argument. The
[finite character numerator](../../../CombUnipotent/Howe/WeylFormula.lean)
and [all its moments](../../../CombUnipotent/Howe/WeylTests.lean)
are available for the full matrix flags, before interpolation.

The [formal identity](../../../CombUnipotent/Howe/WeylAlternant.lean) holds at every complex weight, without a regularity or finite-dimensionality assumption. In the [list coordinates](../../../CombUnipotent/Howe/WeylListTrace.lean) the proof retains the normalization on one and vanishing on the same proper stable ideal. The coefficient at $t^m$ along $\lambda+t\rho$, where $m$ is the number of vanishing factors of the coroot product, evaluates the quotient even when the numerator vanishes to higher order. The determinant expansion below is a separate way to read its numerator for the pole calculation.

## Z4. Singular rows and an optional center check

For distinct complex numbers $a_i$ let $\Delta_A(a)=\prod_{i<j}(a_i-a_j)$. In the following formulas fixed nonzero constants and row ordering signs can be recorded from Z3. We need only their nonvanishing and, in the last case, one common multiplier for both determinants.

| Type | Numerator $A_\nu$ up to a fixed nonzero factor | $\Delta(\nu)$ up to a fixed nonzero factor |
|---|---|---|
| $A$ | $\det(e^{\nu_i h_j})$ | $\Delta_A(\nu)$ |
| $B,C$ | $\det(\sinh(\nu_i h_j))$ | $\Delta_A(\nu^2)\prod_i\nu_i$ |
| $D$, $r>0$ | $\det(\cosh(\nu_i h_j))+\det(\sinh(\nu_i h_j))$ | $\Delta_A(\nu^2)$ |

Here $\nu^2$ means the list of squares. Expand independent signs in the alternating sum. In $D$ the even-sign projector is half the sum of the trivial and the product-of-signs characters, giving the plus sign. An odd reversal of a parameter sign changes the relative sign in $D$. The rank-zero numerator is one.

Take the nonnegative half-neutral list in the skew cases, using a single parameter sign reversal as needed in $D$. For a repeated positive value $r_0$ of multiplicity $b$ replace its rows by the derivatives of orders $k=0,\ldots,b-1$ in the parameter. They are of the form $h_j^k$ times the original function or its parity switch. The same rule applies at every distinct value in type A. At $z$ zero entries in $B,C$ use rows $h_j^{2k+1}$, $0\le k<z$. At $z>0$ zeros in $D$ only the cosh determinant remains, with rows $h_j^{2k}$. To prove this, expand each row at its common value. The first possible nonzero alternating coefficient uses distinct successive Taylor orders. Their coefficient determinant is a Vandermonde in the parameter differences, which cancels the within-block factor of the denominator, up to a nonzero factor at a nonzero common magnitude. At zero expand in $\nu_i^2$, first dividing the odd rows by $\nu_i$ in $B,C$. For the odd determinant in $D$ this last factor remains in the numerator and vanishes at any zero. Cross-block denominators are units. For the exact coefficient use [I182–183](../lifts/confluent-trace.md) on the line $\eta+x\rho$. Carry each sign change and permutation through the slopes as well as the constant terms. The squares of the slopes at a skew zero are distinct. A possible zero slope in $D$ is allowed in the even determinant. The factorials and the extra powers of $2r_0$ at nonzero entries only rescale by nonzero constants. These calculations turn the right side of (Z3) into an actual exponential polynomial with polynomial coefficients in $h$.

For reference the central polynomial map used above is injective and its image on $U^G$ is the full ring of polynomials symmetric in the coordinates in type A, or symmetric in their **squares** in the skew families. Here is a proof useful for the transfer of the parameter. If $z\in Z(U)$ has order $j$, its degree-$j$ evaluation symbol is the restriction of its PBW symbol to the Cartan dual, by the ordered-word calculation of Z1. By [I180](../lifts/center-values.md) this last restriction detects every nonzero invariant symbol. Indeed clear denominators in the conjugation of the Cartan by a Cayley matrix near one. At a regular diagonal the linear part in the diagonal and root directions is invertible, so the lowest nonzero homogeneous term at that diagonal survives. This proves injectivity.

For the direct proof use the singular vectors of
[I38](../lifts/packet-growth.md) and the middle interchange
in even orthogonal type. [I181](../lifts/center-values.md)
now gives generators and separation by power sums, including
the factors $2^{2k-1}$ for an even trace in ordinary
trace-dual coordinates and $1/2$ in the half-trace coordinates.

Alternatively, for any central $z$, Z3 is invariant under replacing $\lambda$ by $w\lambda$. The formal series of $\tau_\lambda$ on the whole Lie algebra has invariant polynomial homogeneous terms, by the trace property. Restriction determines them as just proved. Equality on the diagonal therefore implies equality on powers of arbitrary Lie elements. Polarization gives equality on all symmetrized words, which span $U$ by PBW. Applying it to $z$ proves $W$-invariance of $\chi_\lambda(z)$. In even orthogonal type interchange the last two dual basis vectors. This preserves the positive root set, negates the last coordinate and fixes $\rho$. Transport of the Verma highest line gives invariance under this additional sign for $z\in U^G$. Conversely the leading evaluations of symmetrized invariant traces of powers, with the appropriate scalar normalization of trace duality, give every power sum in the entries or their squares. The power sums generate the symmetric polynomials in characteristic zero. For example subtract multiples of monomials in the elementary symmetric functions to remove the largest decreasing exponent tuple in lexicographic order and use the logarithmic derivative of $\prod(1+t x_i)$ to express those functions through power sums. Induction on degree now lifts every invariant polynomial. This proves the assertion with both the invariant center and the exact half-neutral normalization.

For [#382](https://github.com/jiajunma/unipotentrepn/issues/382) the targets are `BMSZ.Theory.CentralTrace.trace_vanishes` and `diagonal_alternant`. The extra center check gives the equality test needed on both sides of the oscillator. One can use formal exponential sums first and map to power series only for the diagonal identity. A singular value of $\lambda$ is never substituted in a denominator before polynomial division.
