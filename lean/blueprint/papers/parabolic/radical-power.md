# Lifting the radical law by one power

[JAMS A-9.5 #689](https://github.com/jiajunma/unipotentrepn/issues/689) ·
[Upper equations](matrix-radical.md) · [Matrix factors](levi-diagonal.md)

## The formula on an entire fibre

Let $\rho:\widetilde G\to M$ be a monoid homomorphism from a group
to a monoid, including the case of the defining matrices with their
ordinary multiplication. Suppose its fibre over $1$ is central and
every member has $d$-th power $1$ for a fixed positive integer $d$.
This includes the identity cover with $d=1$. For a kernel of order
two take $d=2$ since conjugation must fix the only nonidentity element.

For $a,b\in\widetilde G$ with the same projection, $ab^{-1}$ lies in
that fibre. Indeed the product of the images equals
$\rho(b)\rho(b^{-1})=1$ even without inverses in the target.
Then $a=(ab^{-1})b$ is a product of commuting factors. Raising to
the $d$-th power gives $a^d=b^d$.

Take a real vector space $E$ with a map $n:E\to M$ satisfying
$n(0)=1$ and the one-parameter identity
$$
       n(r x)n(t x)=n((r+t)x)\qquad (r,t\in\mathbf R).
$$
By induction on $k$, $n(x)^k=n(kx)$, also for $k=0$. Suppose $s$
is any choice with $\rho(s(x))=n(x)$ for every $x$. Set
$$
                 L(x)=s(d^{-1}x)^d .                          \tag{L1}
$$
It is independent of $s$ by the fibre calculation. We get
$\rho(L(x))=n(x)$ by the power identity and $d>0$, and $L(0)=1$
by the exponent hypothesis.

## The topological group calculation

Assume $\widetilde G$ is a topological group, the fibre over the
identity has discrete subspace topology and $E$ is a preconnected
topological real vector space. Suppose every point $y$ has a section
of $n$ along $\rho$ continuous at $y$ which projects to $n$ throughout
a neighborhood of $y$. A local inverse of a covering near $n(y)$
composed with a continuous $n$ has this property. No global
continuity of $s$ is assumed. Near $y$ the $d$-th power of $s$
agrees with that of the section by the fibre calculation, so it is
continuous there. Compose with scaling to prove continuity of $L$.

For continuous maps $f,g$ on a preconnected space with
$\rho f=\rho g$, the pointwise quotient $fg^{-1}$ is continuous
into the discrete fibre and thus constant. If $f=g$ at one point,
they agree everywhere. In particular $L$ is the unique continuous
lift of $n$ taking zero to one.

Suppose a continuous product $m:E\times E\to E$ has
$m(0,0)=0$ and $n(m(x,y))=n(x)n(y)$. Apply the preceding comparison
on the preconnected product to $L(m(x,y))$ and $L(x)L(y)$.
They agree at $(0,0)$, hence
$$
                      L(m(x,y))=L(x)L(y).                    \tag{L2}
$$
For $g\in\widetilde G$ with a linear map $A:E\to E$
satisfying $\rho(g)n(x)\rho(g^{-1})=n(Ax)$, conjugate the choice
$s(d^{-1}x)$ by $g$. Its projection is $n(d^{-1}Ax)$ by linearity.
Taking powers gives $gL(x)g^{-1}=L(Ax)$ without any connectedness
of the group of such $g$.

## The real skew chart

Use $E=X\times Z$ from the real upper equations. Its factors are
real subspaces of grades one and two, with the half commutator
$B$ of two first-grade inputs landing in $Z$. The chart $n$ is the
[polynomial chart](matrix-radical.md), so $n(0)=1$ and its product is
$$
           m((x,u),(y,v))=(x+y,u+B(x,y)+v).
$$
This is continuous by matrix multiplication, the subspace topology
and real scalar multiplication. For proportional first entries
$B(rx,tx)=0$ by bilinearity and $B(x,x)=0$. Thus along any real
line $m(ra,ta)=(r+t)a$, giving the required identity. The vector
space and its square are preconnected. The power construction now
gives the continuous radical law upstairs with the stated fibre
and local section inputs. It uses the full preimage of the Levi in
the conjugation formula. Realizing the coordinate action for each
Levi element, selecting the specified group and its lift, smooth
regularity and the modulus computation remain separate.

[The diagonal action](levi-action.md) identifies the coordinate transformation in the real skew slices.
