# Unitary doubling and detection in the smooth lift

[AC companion](README.md) · [#410](https://github.com/jiajunma/unipotentrepn/issues/410) · [#431](https://github.com/jiajunma/unipotentrepn/issues/431) · [#432](https://github.com/jiajunma/unipotentrepn/issues/432) · [JAMS Theorem 12.5 and the following AC assertion](https://doi.org/10.1090/jams/1082) · [A08](../../../../papers/BMSZ_correction.tex#L83)

We will prove that **every prescribed first row with an available signed extension survives the smooth quotient**. The proof computes the sum of all two-step pairings over the intermediate signatures. The Gram matrices separate their contributions. At the end we use the signed parabolic formula to isolate a single prescribed signature.

## AD1. The three Hermitian spaces

Let $W$ have dimension $n$, let $k>0$, and let $Z$ be $W$ with $k$ hyperbolic planes added. Write
$$
       N=n+k,\qquad m=n+2k=\dim Z,\qquad
       D=W\oplus(-Z).
$$
Then $D$ has signature $(N,N)$. Let $V$ range over one fixed space of each signature of dimension $N$. Use the actual unitary groups $G_W,G_V,G_Z,G_D$, including the determinant cover at $W,Z,D$ for $N$ odd, and at $V$ for $n$ odd. Let $\sigma$ be a smooth moderate Fréchet input on $G_W$ with finite-length compact-finite module $M$, invariant continuous positive definite form and the estimate (41) of [AP3](unitary-integral.md#ap3-propagation-with-the-exact-margin) for $k'\le k$. Require the prescribed central sign. We use the corresponding Hilbert completion $\mathcal H_\sigma$.

Consider
$$
     \mathcal I_Z(\mathcal I_V(\sigma))
$$
where both integral quotients use (42). For the second one AP3 applies with $k'=k$ in its new notation. These are smooth quotients of the completed tensors with possibly zero underlying space. The goal of the calculation is the following isomorphism of compact-finite pair modules, using normalized induction and the real parabolic of a $k$-plane in $Z$,
$$
  \bigoplus_{\dim V=N}
       \mathcal I_Z(\mathcal I_V(\sigma))_{K_Z}
       \simeq
      \left(\operatorname{Ind}_{P_Z}^{G_Z}(\mathbf1\otimes \sigma)\right)_{K_Z}.
 \tag{45}
$$
Here subscripts in (45) mean compact-finite vectors, and the Levi uses exactly (8) of [AI2](type-induction.md#ai2-the-parabolic-its-differential-and-the-family). The unit character on $\mathrm{GL}_k(\mathbf C)$ in this splitting is part of the claim.

The two oscillators in a summand combine by the following real-linear symplectic isomorphism
$$
   \operatorname{Hom}(W,V)\oplus\operatorname{Hom}(V,Z)
       \longrightarrow \operatorname{Hom}(D,V),
       \qquad (A,B)\longmapsto(A,B^*).
 \tag{46}
$$
The star is the adjoint for the **original** Hermitian forms. Taking it conjugates the trace pairing and reverses its imaginary part, canceled by the minus on $Z$. The action becomes the left action by $G_V$ and inverse right action of the embedded $G_W\times G_Z$. On the cover of $D$ the root is $z_D=z_W z_Z$. On the common cover of $V$ the two central signs cancel since $n,m$ have the same parity. These give precisely the lifts of (46). To check them, apply the two quantizations to the same Heisenberg translations via the isomorphism. The derivatives agree by the symmetrized quadratic formula (14). On components the only remaining ambiguity is the kernel action just computed, including $W=0$. The connected matrix groups follow from polar decomposition. Thus the tensor product of the two Schwartz models identifies on pure tensors with the split Schwartz model up to a fixed unit phase. One can use a direct sum of the position spaces and then the metaplectic change of symplectic coordinates. The image of the span of pure tensors is Schwartz-dense by the polynomial Gaussians of V3, and the Hilbert completions agree by ordinary product integration. The statements here need only this dense span and its isometric, continuous transport.

## AD2. The square model and the normalized evaluation

Write $D=L\oplus L'$ in paired maximal isotropic bases, with form matrix $\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)$. Let $J_V$ denote the signature matrix of $V$. A vector in the last Hom space in (46) is a pair $(T,U)$ of complex $N$ by $N$ matrices, the restrictions to $L,L'$. Use $T$ as position and the real pairing
$$
        p_U(T)=\operatorname{Im}_{\mathbf R}\operatorname{tr}(U^\dagger J_V T)
$$
for momentum, where $\operatorname{Im}_{\mathbf R}$ is real-valued and $\dagger$ denotes ordinary conjugate transpose. The alternating form is $p_{U'}(T)-p_U(T')$. Choose the position scale so the Heisenberg operator for $(Q,U)$ is
$$
     \Phi(T)\longmapsto
           \exp(i(2p_U(T)+p_U(Q)))\Phi(T+Q).
$$
Multiplication verifies the imaginary-part law. This is just the common dilation of the real coordinates of AH1.

In the stabilizer $P_D$ of $L$ write
$$
    d(a)=\begin{pmatrix}a&0\\0&a^{-\dagger}\end{pmatrix},\qquad
    n(Y)=\begin{pmatrix}1&iY\\0&1\end{pmatrix},\qquad Y=Y^\dagger .
$$
Use the sheet through the identity for the radical, and for $d(a)$ the splitting $z_D=\det a/|\det a|$ when covered. With these choices, writing $\Omega$ for the split oscillator, the formulas are
$$
 \begin{aligned}
 (\Omega(v)\Phi)(T)&=\Phi(v^{-1}T)   &&(v\in G_V),\\
 (\Omega(d(a))\Phi)(T)&=|\det a|^N\Phi(Ta),\\
 (\Omega(n(Y))\Phi)(T)&=
       \exp(-i\operatorname{tr}(Y T^\dagger J_V T))\Phi(T).
 \end{aligned}
 \tag{47}
$$
In the first line $v$ acts through its matrix image. In the second the real determinant of right multiplication by $a$ is $|\det a|^{2N}$. In the third the momentum changes by $U\mapsto U-T iY$, whose pairing with $T$ adds $\operatorname{tr}(YT^\dagger J_V T)$. Conjugation of the displayed translations and multiplications proves this sign. To see there is no additional continuous scalar, differentiate. A real position transformation contributes its linear vector field and half its divergence by symmetrization. A pure momentum shear contributes its quadratic multiplication with zero constant. These are exactly the derivatives of (47). The matrix groups on the split sheets are connected and the genuine deck action supplies the remaining sign. For the interchange $w$ of $L,L'$ use either lift. It acts by Fourier transform for the perfect pairing of positions and momenta, up to a nonzero normalization and phase. Indeed this transform interchanges the translations and modulations as required, and an operator commuting with both is scalar by the Heisenberg calculation in V3–V4. In particular evaluation after $w$ at zero is a constant $c_w\ne0$ times ordinary integration.

Put
$$
               F_\Phi(d)=(\Omega(d)\Phi)(0),\qquad d\in G_D .
$$
It is invariant under the commuting $G_V$ action on $\Phi$. The covariance under $P_D$ on the left is $|\det a|^N\chi_D$, where $\chi_D$ is trivial on the split sheet and is the genuine sign on the other if present. The positive factor is the half modulus. In fact the real action on the Hermitian radical is $Y\mapsto aYa^\dagger$ of determinant $|\det a|^{2N}$, as seen on diagonal positive singular values and unitary factors. Thus these are smooth normalized sections, with right translation, or sections on $Y_D=G_D/P_D$ using $F(d^{-1})$. They depend continuously on $\Phi$ on the compact picture in each smooth seminorm by the differentiated Schwartz action.

We describe their Hilbert norm precisely up to a common choice of positive scalar. In tangent coordinates at a flag the modulus of the determinant on the quotient tangent space is the inverse of the modulus on the radical, by the invariant pairing with the opposite radical. A half-density is a line whose coordinate is multiplied under transport by the inverse square root of the absolute tangent determinant. Hence the section law is the tensor of this line with the unitary scalar $\chi_D$, and integrating its squared modulus gives the invariant norm. The chart $d=w n(Y)$ in the right translation convention gives the planes $n(-Y)w^{-1} L$. It parametrizes all maximal isotropic planes transverse to $L$. Translations in $Y$ act by the radical, so the squared norm in the displayed frame integrates against a constant multiple of Lebesgue measure $dY$. This can also be read directly from the graph coordinates, whose isotropy equation is skew Hermitian.

For the null complement and a second useful chart, decompose $D$ into its positive and negative parts. Projection to the positive part is an isomorphism on every maximal isotropic plane, so the planes are the graphs of $U\in\mathrm U(N)$. Failure of transversality is the zero set of a nonzero determinant in this matrix, since complementary planes exist. Such a set has zero compact Haar measure. Indeed a Cayley chart is rational with positive smooth density in its real coordinates. The rational determinant cannot vanish on an open chart unless it vanishes everywhere. To see this, starting at a point of an open zero set multiply by exponentials of skew Hermitian matrices, use the identity of analytic functions along each real line, and use diagonalization of a unitary matrix to reach every point. A nonzero real polynomial has null zero set by induction on the variables and Fubini. A finite cover by translated charts proves the claim. The same argument will apply to other rank failures on this space.

## AD3. Gram integration and all compact types

Use Lebesgue measures on the position matrices and on $\operatorname{Herm}_N$, the real space of Hermitian matrices. Put $H(T)=T^\dagger J_V T$. Over the invertible matrices the image of $H$ is the open set $\mathcal H_V$ of forms of signature $V$. Every fibre is one free left orbit of the matrix group $\mathrm U(V)$. There are regular smooth sections locally, by choosing a basis orthogonal for a given form and then performing Gram–Schmidt with its nonzero signed pivots on nearby forms, normalizing by positive square roots of absolute values. These sections give product charts with the group. Singular matrices in either space form a null set by the polynomial argument. In these charts
$$
           dT=C_V\,dH\,dv,\qquad C_V>0 ,
 \tag{48}
$$
for the left group variable $v$. Indeed left translation preserves $dT$ since $|\det v|=1$, so the density relative to Haar depends just on $H$. Changing a section right-translates the group variable, preserving its measure. Right multiplication $T\mapsto T a$ changes $dT$ and $dH$ by the same factor $|\det a|^{2N}$. It acts transitively on the base, so the density is constant. Inflate along the compact sheet kernel by absorbing the finite measure normalization. These arguments prove (48) by the ordinary Jacobian rule. No choice of a global section is necessary.

Write $G_\Phi(H)$ for the group integral $\int\Phi(vT_H)\,dv$ on the fibre in the fixed measure convention, extended by zero to the other signatures. It is $L^1$ by (48). It is $L^2$ as well. Here are the absolute estimates needed for this conclusion. Bound two Schwartz functions by a constant times $(1+\|T\|^2)^{-b}$ for $b$ large. This majorant is integrable and bounded. For the overlap integral over $T$ after $v^{-1}$ acts on one function, keep just the expanding coordinates of $v^{-1}$ in that majorant and the remaining coordinates in the other. Integrate them separately and change variables in the expanding coordinates. The logarithms of the expanding singular values of $v^{-1}$ on each of the $N$ columns are its positive parameters $s_i$, each repeated twice over the reals. The bound is therefore $C\exp(-2N\sum_i s_i)$. It integrates by (39) for dimension $N$. This estimate also holds for the absolute values of the two functions. Using it in (48) and changing the group variable along the orbit gives, with a positive constant depending only on measures,
$$
   \int_{G_V}(\Omega(v)\Phi,\Psi)\,dv
        = C'_V\int_{\operatorname{Herm}_N}
                         G_\Phi(H)\overline{G_\Psi(H)}\,dH .
 \tag{49}
$$
Taking absolute functions first justifies Fubini and proves square integrability without using the asserted identity for an unproved integrable product.

Equations (47) and (48) give
$$
   F_\Phi(w n(Y))=c_w C_V\int_{\operatorname{Herm}_N}
                    G_\Phi(H)e^{-i\operatorname{tr}(YH)}\,dH .
 \tag{50}
$$
Fourier Plancherel on this real vector space with its positive trace form and the norm in AD2 now give
$$
             \int_{G_V}(\Omega(v)\Phi,\Psi)\,dv
                 =c_V (F_\Phi,F_\Psi)_{\rm Sieg},\qquad c_V>0 .
 \tag{51}
$$
The normalizations of Fourier transform only enter as squared absolute constants and positive changes of Lebesgue measure. Equivalently take the unitary Fourier transform in orthonormal coordinates and rescale $Y$ by $1/(2\pi)$. Plancherel for $L^1\cap L^2$ follows here also by multiplying the transform by Gaussian cutoffs and using the $L^2$ approximate identity on the original side. Use nonnegative diagonal squares and polarization. Fourier inversion on Schwartz functions and density then give the full unitary transform.

As $V$ varies, the images in (51) are mutually orthogonal because their inverse transforms are supported on disjoint signature sets. Their sum is dense in the entire Siegel Hilbert space. In fact each smooth function supported compactly inside a signature set is $G_\Phi$ for a compactly supported smooth $\Phi$. Use finitely many product charts from (48), a partition of unity on that compact support and a group bump of mass one in each chart. Extend by zero. The union of the signature sets has null complement, and compactly supported smooth functions there are dense by truncation and ordinary Euclidean smoothing. Use (50) and surjectivity of the unitary Fourier transform.

We will use a stronger density in the **uniform** norm. The sum of the images contains all compact-finite sections. Indeed each compact isotype in the Hilbert space is finite dimensional. For clarity, project in the compact group picture by convolution with a finite sum of matrix coefficients. The translates of the kernel span a finite-dimensional space of smooth functions. The lift of the section to the compact group has the prescribed compact stabilizer character, so this convolution gives finite-dimensional range and smooth output. It extends to $L^2$ by compact integration. Each image in (51) is stable under these projections since averaging commutes with evaluation at zero on the Schwartz space. Project the dense sum. In finite dimension the projected sum is the entire isotype. Finally the compact polynomial kernels of [V1](passage.md#v1-an-elementary-compact-approximation) converge uniformly on continuous sections in the lifted compact picture. This proves uniform density of the sum. For calculations on the original tensors one may also take the dense pure spans in (46), by continuity of evaluation on the compact picture.

## AD4. The absolute overlap on a compact unitary matrix

We require an integrable bound **uniform in the sections for their compact supremum norms**. Write $\Pi$ for the split Siegel representation and $u_i$ for the Cartan parameters of $h\in G_W$. Embed $h$ in $G_D$ acting trivially on $Z$. The integral over $Y_D$ of the product of the absolute values of $\Pi(h)F$ and $F'$ is bounded by
$$
   C\|F\|_\infty\|F'\|_\infty
        (1+u_1)^a\exp\left(-\sum_{i=1}^a(N-2i+2)u_i\right),
 \qquad a=\operatorname{rank}_{\mathbf R} G_W .
 \tag{52}
$$
Take the norms relative to compact mass and the unit scalar line.

Here is the proof. In the $\mathrm U(N)$ picture of AD2 an element with blocks $A,B,C,D_1$ in the positive and negative splitting acts by
$$
         U\mapsto U'=(C+D_1U)(A+BU)^{-1}.
$$
Writing the tangent as $U Z_1$ for skew Hermitian $Z_1$, its new skew coordinate is
$$
       (A+BU)^{-\dagger}Z_1(A+BU)^{-1}.
$$
Indeed $(A+BU)^\dagger (U')^\dagger(D_1-U'B)U=1$ by the block isometry equations. The absolute determinant on skew Hermitian coordinates is $|\det(A+BU)|^{-2N}$. In the pullback of a half-density use its square root. For either $h$ or $h^{-1}$ the compact factors can be absorbed in Haar measure. Thus it suffices to bound
$$
       \prod_i(\cosh u_i)^{-N}
           \int_{\mathrm U(N)}|\det(1-RU)|^{-N}\,dU,
 \qquad R=\operatorname{diag}(\tanh u_1,\ldots,\tanh u_a,0,\ldots,0).
 \tag{53}
$$
The minus sign can be absorbed by $U\mapsto -U$. The unitary coordinate measure is ordinary Haar by the two transitive compact factors.

Eliminate the diagonal entries in the displayed order, keeping the exponent $N$ unchanged. In dimension $l=N-i+1$, put $r=\tanh u_i$ and write
$$
   U=\begin{pmatrix}z&b\\c&D_2\end{pmatrix},\qquad
   R=\operatorname{diag}(r,R').
$$
The determinant is $(1-r z)\det(1-R'M)$, where
$$
                M=D_2+c\,r(1-rz)^{-1} b .
$$
This matrix is a contraction. For input vector $(t,w)$ and output $(t',w')$ of $U$, impose $t=r t'$, which is solvable since $r<1$. Then $w'=Mw$ and norm equality gives $\|w'\|\le\|w\|$. Left and right multiplication by the block unitaries $1\oplus U_1,1\oplus U_2$ leave $z$ fixed and replace $M$ by $U_1 M U_2$. Insert their independent Haar averages into (53).

For any contraction $M$ this double average of $|\det(1-R'U_1 M U_2)|^{-N}$ is bounded above by the corresponding integral on $\mathrm U(l-1)$ with $M=1$. Diagonalize the singular values by the two Haar factors. Insert independent phases on that diagonal using invariance again. With the other coordinates fixed the determinant to the power $-N$ is holomorphic in each individual disk including its boundary because $\|R'\|<1$. The circular mean of its absolute value is nondecreasing in the radius. For example the expansion of the Poisson kernel gives its values on the smaller circle as probability averages of the larger boundary values, by the power series and the positive kernel $(1-s^2)/|1-s e^{it}|^2$. Integrate the triangle inequality. Increase each singular value to one. This proves the estimate and leaves an integral of the same form in dimension $l-1$ with no conditioning on $z$.

For the remaining scalar factor the first entry $z$ has density $(l-1)(1-|z|^2)^{l-2}/\pi$ on the disk. Indeed the first column is uniform by transitivity and averaging. Normalize an independent standard complex Gaussian vector to obtain that law. The squared moduli before normalization are independent exponentials by polar integration. The sum of the last $l-1$ has density $s^{l-2}e^{-s}/(l-2)!$ by convolution, which gives the displayed density by taking the ratio with the total and the independent uniform phase. Here $l\ge2$ since $a\le n/2$. For $r\le1/2$ the integral is bounded. Otherwise $|1-rz|$ is bounded below by a constant times $(1-r)+|1-z|$ since $\operatorname{Re}(1-z)\ge0$. Also $1-|z|^2\le2|1-z|$. Hence the scalar integral is at most
$$
       C\int_0^2\frac{t^{l-1}\,dt}{(1-r+t)^N}
       \ \le\ C'(1+u_i)\exp(2(i-1)u_i).
$$
Split at $1-r$ and use $1-r=2/(1+e^{2u_i})$. The case $i=1$ gives the logarithm. The last remaining diagonal is zero after $a$ steps, giving integral one. Multiplying with the hyperbolic cosines proves (52).

Multiplication by the input bound (41) and Haar bound (39) leaves the strictly positive margin
$$
        (N-2i+2)+(n-2i+2-k')-2(n-2i+1)=k-k'+2 .
$$
Thus
$$
   \int_{G_W}(\Pi(h)F,F')_{\rm Sieg}\,(\sigma(h)w,w')\,dh
 \tag{54}
$$
converges with absolute values **inside the flag integral**, uniformly for bounded compact supremum norms and bounded input seminorms as in (41). This strength is needed to truncate in the open orbit. Convergence of a scalar inner product alone would not establish it.

## AD5. The open orbit and the character of its stabilizer

Inside $Y_D$ take the open set of planes projecting onto $W$. It has full measure. Indeed the condition is given by maximal minors in the unitary graph picture of AD2 and examples are given below. For such a plane $L_1$,
$$
          E=L_1\cap Z,\qquad \dim E=k
$$
is totally isotropic in $Z$. Its perpendicular contains the $Z$ projection of $L_1$, and the induced map $W\to E^\perp/E$ is an isometry by isotropy. Conversely the preimage of the graph of any such isometry in $W\oplus E^\perp$ is a maximal isotropic plane with that intersection. These constructions are smooth inverses, by bases on the nonzero minors. They exhibit the open as a bundle over the isotropic $k$-planes in $Z$ with fibre the isometries. The group of $Z$ acts transitively on the base by compact transitivity as in AI2. Every residual isometry extends in its parabolic by the Witt decomposition. In particular this is a single open orbit.

Fix $E_0$ and identify its middle space isometrically with $W$, using inclusion $j$ in a Witt decomposition. Put
$$
     L_0=\{(w,jw+e): w\in W,\ e\in E_0\}.
$$
Let $P_Z$ stabilize $E_0$, and write $a$ for its linear component and $p_0$ for its residual component on $W$, lifted by (8) when needed. Thus $(p_0,p)$ for $p\in P_Z$ stabilizes $L_0$. On this plane the determinant is $\det(p_0)\det(a)$ in matrix coordinates. The half-density factor from $P_D$ is $|\det a|^N$. Its compact scalar is **one**. Indeed in the covered case
$$
     z_D=z_{p_0} z_p=z_{p_0}^2\det a/|\det a|
                    =\det(p_0)\det a/|\det a| ,
$$
exactly the connected splitting at $L_0$. Conjugating the stabilizer to $P_D$ preserves the determinant and the root, so this computation works with any fixed transport of $L$ to $L_0$. A deck element in one factor alone acts by its genuine sign. The half modulus in $G_Z$ for $P_Z$ is also $|\det a|^N$. On the off-diagonal complex maps from the middle to $E_0$ the real determinant contributes $|\det a|^{2n}$ and on the skew Hermitian corner $|\det a|^{2k}$. The radical is unipotent. This proves the claimed normalization with trivial linear character.

We describe the restriction of the Siegel Hilbert space. On the fibre over $E_0$ use the frame $\eta\in G_W$ at $(\eta,1)L_0$. Use the vector at $L_0$ transported by $(\eta,1)$ for the scalar line. Opposite lifts give the required sign, so fibre functions have the prescribed parity. The smaller action is left translation $f(\eta)\mapsto f(h^{-1}\eta)$. The residual action of $p\in P_Z$ on the normalized fibre is right translation $f(\eta)\mapsto f(\eta p_0)$. Indeed
$$
          (\eta,p)L_0=(\eta p_0^{-1},1)(p_0,p)L_0 .
$$
The half-density factor already calculated is exactly the parabolic one. Equivalently the tangent sequence to the open bundle splits its density into a base density and a fibre density by the determinant of a block triangular change of basis. The fibre uses Haar density because both translations preserve it. Thus in the compact picture for $G_Z$ the Hilbert norm is integration over the compact group of $Z$ of the squared fibre $L^2(G_W)$ norm, up to a single positive constant. Choose the base line scale to make that constant one, absorbing the measure of a deck kernel in this choice. This identifies the extension from the open orbit with normalized induction from $P_Z$ of the stated fibre representation. The complement is null, so the Hilbert norm has no other summand.

## AD6. The open pairing and its image

For a section compactly supported in the open orbit, write its fibre function at compact coordinate $l$ of $G_Z$ as $f_l(\eta)$. For the tensor with a vector $w$ of the input put
$$
        \mathcal T(F\otimes w)(l)=
                 \int_{G_W} f_l(\eta)\,\sigma(\eta^{-1})w\,d\eta .
 \tag{55}
$$
The two signs cancel. Compact support on the open gives a common compact range for $\eta$ over the compact base coordinates, as is also seen from finitely many compact local trivializations and compact transitions. The integral is a vector of $\mathcal H_\sigma$. The left action paired with the diagonal action on $w$ leaves (55) unchanged. Right translation by $p_0$ takes it to $\sigma(p_0)$ times itself. Thus, by the two actions of AD5, it defines a $G_Z$-intertwining map to the Hilbert normalized induction with fibre $\mathcal H_\sigma$. Denote that Hilbert space by $\mathcal J$.

The pairing (54) is exactly the inner product of the images under (55). In compact base coordinates use $s=h^{-1}\eta$ so $h=\eta s^{-1}$. The scalar in the resulting double integral is
$$
       (\sigma(\eta s^{-1}) w,w')
          =(\sigma(s^{-1})w,\sigma(\eta^{-1})w').
$$
This is the inner product required under (55). The integration is absolute for compact support by the compact parameter ranges. In particular the inducing module is $\sigma$ with the stated splitting, and the inverse in (55) is fixed by this identity.

For any continuous section choose scalar cutoffs bounded by one, supported compactly in the open and tending to one there. For instance take continuous functions of the distance to its closed complement in the compact graph model. The truncated images under (55) form a Cauchy sequence in $\mathcal J$. Indeed the squared norm of a difference is (54) with the two differences inserted. The absolute integral in AD4 for the original sections gives a common integrable majorant up to a factor four, and the two pointwise differences tend to zero almost everywhere. This proof gives independence of the cutoffs, preservation of (54) and continuity from the compact uniform norm and an input seminorm. It also gives equivariance. A fixed group element transports the cutoffs to another allowed family and preserves the open. The same argument handles finite sums and their pairings by polarization. Thus $\mathcal T$ is defined on all the sections used in AD3 even when (55) would not be an absolutely convergent vector integral in a fixed trivialization.

Its image is dense in $\mathcal J$. In a local compact trivialization choose a scalar bump in the base with compact support in the chart and a small fibre bump about the identity of mass one. When covered, replace the fibre bump by its projection to the required parity, using the sign idempotent. This leaves (55) unchanged for a matching $w$. The images of these sections tend in Hilbert norm to the base bump times $w$ by strong continuity of $\sigma$. These sections have compact support inside the open and extend by zero. Local bump sections with values in the dense smooth input span a dense subspace of $\mathcal J$, by finite trivializations, approximation of scalar $L^2$ functions and finite sums of simple tensors. Thus the same is true with the sections $F_\Phi$ of AD3 since their sum is uniformly dense and the extended map has the preceding uniform bound for each fixed $w$.

## AD7. Two successive radicals and the compact-finite isomorphism

Take pure vectors $\psi\otimes\phi\otimes w$ in the two oscillators and the input, and a second such vector with primes. Write $\Phi$ for the transport of the two oscillator vectors by (46). Before either radical, the final inner product is
$$
   \int_{G_V}\int_{G_W}
       (\omega_{Z,V}(1,v)\psi,\psi')
       (\omega_{V,W}(v,h)\phi,\phi')
       (\sigma(h)w,w')\,dh\,dv .
$$
By AP3 we may integrate in $v$ first. Equation (46) and (51) turn this into $c_V$ times (54) with $F_\Phi,F_{\Phi'}$. Thus, for each $V$, the map
$$
        \psi\otimes\phi\otimes w
               \longmapsto \sqrt{c_V}\,
                         \mathcal T(F_\Phi\otimes w)
 \tag{56}
$$
has exactly the seminorm of the resulting iterated positive quotient. It therefore factors isometrically on the dense image of these tensors in that quotient and extends to its Hilbert completion. The density follows directly from the density of finite sums of elementary tensors in each completed projective tensor product and surjectivity of the two quotient maps. In particular if the first radical is the entire space the contribution of that $V$ to (56) vanishes.

Different $V$ give orthogonal images even after the open integral. For every $h$ the section $\Pi(h)F_\Phi$ belongs to the same signature image by equivariance. It is orthogonal to the other signature image by AD3, so (54) vanishes across the two images. By AD6 the sum is dense. This proves that the sum of the Hilbert completions maps unitarily onto $\mathcal J$, equivariantly for $G_Z$. Covariance holds already on (56), since the action there is on the second oscillator for the $Z$ group and the actions in (46) commute. Extend by continuity. This comparison is between the actual radical norms, with the positive constants retained separately.

To pass to (45), a Hilbert completion here does not introduce new compact-finite vectors. On the input the compact character projection has finite-dimensional range on the dense smooth representation, so its Hilbert range is that same space. On each of the intermediate and final smooth quotients this applies as well. Indeed AH2 and A3 give finite length and finite multiplicities of the full algebraic lift for the input bound, and [V6](passage.md#v6-the-analytic-projections) gives a surjection onto compact-finite vectors of each smooth quotient. For arbitrary finite-length input without one specified smaller bound one can choose the regular nilpotent bound. If its first height exceeds $k$, the estimate for nilpotence from (18) alone still suffices for A3. In the nonempty general linear case the regular first height is one, which is already at most $k$. At the second step nilpotence and finite length apply in the same way. These arguments include the full Hausdorff quotient whenever used. All these dense images project onto the corresponding finite-dimensional Hilbert isotypes by exact compact integration.

For $\mathcal J$ use the compact picture of [C3](compact.md#c3-compact-finite-normalized-sections). Projection on a fixed compact type uses a finite matrix coefficient kernel. It sends a square-integrable section to a finite sum of scalar matrix coefficients times Hilbert vectors. Covariance on the compact Levi makes the span of its values a finite compact Levi module. The vectors in that span belong to the original compact-finite input by the preceding paragraph. The space of such sections of the fixed type is finite dimensional by the compact Hom description and coincides with that of the smooth normalized induction. Its Lie action is the same by differentiating the continuous inclusions into the Hilbert spaces on smooth vectors. The same reasoning applies to the isometric images in (56), since their restrictions have continuous Hilbert norms and intertwine the group. This proves the pair isomorphism (45), including the differential, without identifying any arbitrary smooth completion by its compact spectrum.

## AD8. Detecting a prescribed first step

Now let $M$ be a nonzero single-line input from the good recursion, with generator diagram $E$ and columns $c'$, $k\ge c'_1$ of the same parity as the other columns if any. Its cover bit must be $N\bmod 2$. Let $F$ be any permitted first extension of columns $(k,c')$ and tail $E$. Take $V$ of its exact signature. Its new count at length one has total $k-c'_1$. Form the final diagram
$$
             D_F=((0,0),F_1,F_2,\ldots).
$$
Here $F_i$ counts the rows of length $i$. The final columns are $(k,k,c')$ and its signature is the signature of $W$ plus $(k,k)$ since each of the first $k$ rows has been lengthened by two from $E$, padding by zeros. Thus the fixed $Z$ in AD1 works for **every** intermediate $F$. The first two column heights are allowed to be equal.

By [AI5](type-induction.md#ai5-column-insertion-and-the-signed-tests) with one linear block of size $k$, the rank at $D_F$ on the right of (45) is one. On the left each second integral row is a quotient on compact-finite vectors of the full algebraic lift of its intermediate integral module. By (19) its rank at $D_F$ is bounded by the rank at $F$ of that intermediate module. It is zero for every other signature, since the kernel quotient has exactly the signature of $F$. The first integral module is itself bounded above by the rank one of its algebraic lift by AH3 and V6. Thus the left side at $D_F$ reads
$$
         1 \ \le\ \operatorname{rank}_F\mathcal I_V(\sigma)\ \le\ 1 .
$$
The first integral quotient is nonzero for the prescribed $V$. By AH6 the first full algebraic lift is simple. The two surjections of compact-finite modules from it to the full smooth lift and then to the integral lift are consequently isomorphisms. Their full orbit class is the line of (19). The actual smooth map from the full quotient to the integral quotient is also an isomorphism. Its closed kernel has no compact-finite vector, hence is zero by V1 applied to the kernel. It is onto by construction, so the Fréchet open mapping theorem gives the inverse. The integral quotient is irreducible as a smooth representation since every nonzero closed invariant subspace contains a nonzero compact-finite vector by V1 and then contains the dense simple pair module. Its invariant positive form is AP5.

Starting with the matching empty seed, (43) supplies the new estimate at each step and permits induction through every painting. At $W=0$ and $k=1$ the final signature is $(1,1)$. The two possible first signatures give the two signs at length two, each with coefficient one. If $k=c'_1$ the length-one count is empty, so precisely one intermediate signature can contribute. At all widths the argument proves the same full smooth, integral and algebraic top class. The uniform upper bound for *all other* simple pair modules is independent, in [AQ6](quiver.md#aq6-one-orbit-per-signed-product).

For [#431](https://github.com/jiajunma/unipotentrepn/issues/431) start with (48), (50) and the signature separation. For [#432](https://github.com/jiajunma/unipotentrepn/issues/432) prove (52) by the single-coordinate contraction, then the norm identity and density of (55). For [#410](https://github.com/jiajunma/unipotentrepn/issues/410) the targets `BMSZ.AC.TypeA.unitary_double_integral`, `unitary_step_nonzero` and `smooth_history_single` require the sheet computation, Fubini on the actual tensors, the descent of (56) to the two radical norms and the signed test of AD8.
