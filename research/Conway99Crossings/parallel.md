# Three parallel red lines constrain the other five grids

[中文](parallel.zh.md) · [Colouring lemma](colour.md) · [Basic counts](README.md) · [105 for any number of red lines](grid105.md)

In an $\operatorname{srg}(99,14,1,2)$ call triangles lines and induced $3\times3$ rook graphs grids. The degree $d_T$ of a line $T$ counts its grids. A line of degree six is red. Each grid has two parallel triples, its rows and its columns.

**Theorem.** Suppose the three rows $T_0,T_1,T_2$ of a grid $Q$ are red. Fix one of them, $T_i$. In each of its five other grids take the two lines parallel to $T_i$. Among these ten lines, **the lines of degree four occur in at most one of the five grids**. The sum of the ten degrees is at most 32.

The proof needs no enumeration. It assigns a unit vector to each of fifteen triangular prisms. Prisms of different colours are joined by a perfect matching. The absolute inner product is $1/2$ if the matching maps a triangular face to a triangular face, and $1/6$ otherwise.

## 1. Five prisms in each of three colours

Give $T_0,T_1,T_2$ colours $0,1,2$ respectively. Each exterior vertex has a unique neighbour in $Q$ and takes its colour. By the [colouring lemma](colour.md) each line is monochromatic or has all three colours. A red line is parallel to another red line in at most one grid, so none of the ten lines in the theorem is red. [Degree five is impossible](README.md), so each has degree at most four.

For fixed $i$, removing $T_i$ from each other grid on it gives five triangular prisms. The two triangular faces in each are the lines parallel to $T_i$ in that grid. Distinct grids on the same line meet only in that line. Thus the prisms are disjoint and cover the thirty exterior vertices of colour $i$.

Different prisms of the same colour have no edges between them. A vertex of one already has its unique neighbour in the grid of the other on $T_i$. Between any two prisms of different colours the edges form a perfect matching. For example, an exterior vertex of colour 0 has no neighbour on $T_1$, so its unique neighbour in each other grid on $T_1$ lies in the corresponding prism. The reverse statement holds too.

**Other grids on a face.** Take a face $W$ of a prism $P$ of colour 0. In any grid $H$ on $W$ other than the original grid with $T_0$, the other two parallel lines are faces of prisms of colours 1 and 2 respectively.

Indeed each vertex of $W$ has just four neighbours of its colour, three in $P$ and one on $T_0$. Its two monochromatic lines are already the row and column in the original grid. Two intersecting lines determine at most one grid, so each transversal to $W$ in $H$ has all three colours. The six other vertices are exterior to $Q$ because each has a neighbour of a different colour on $W$, while vertices of $W$ see only their own colour in $Q$. Taking $W$ as the first row, the other rows use only colours 1 and 2, so each is monochromatic and their colours differ. With no edges between distinct prisms of one colour, each row is in one prism.

Different such grids $H$ must use different prisms of colour 1. Specifying the prism fixes the transversal neighbours of all three points of $W$ by the perfect matching, hence fixes the grid. The same holds in colour 2.

## 2. Fifteen unit vectors

Let $A$ be the adjacency matrix and $J$ the all-ones matrix. Put $M=3I-A+J/9$. From $A^2+A=12I+2J$ and $AJ=14J$ we get $M^2=7M$. Give the two faces of each prism arbitrary opposite signs and put

$$
f_P=\mathbf1_{W^+}-\mathbf1_{W^-},\qquad
u_P=M f_P/\sqrt{84}.
$$

Every vertex has two neighbours of its sign and one of the other sign in the prism, so $f_P^\top M f_P=12$ and $\|u_P\|=1$. The five vectors of a given colour are mutually orthogonal. For prisms $P,P'$ of different colours,

$$
\langle u_P,u_{P'}\rangle=-f_P^\top A f_{P'}/12.
$$

If $a$ edges of the matching go from the positive to the positive face, $a$ also go from negative to negative. The inner product is $-(4a-6)/12$. Its absolute value is either $1/2$ or $1/6$, with the former exactly when whole faces map to whole faces.

**For a fixed vector, at most three vectors of a second colour can give an absolute inner product of $1/2$.** Otherwise the squared length of the projection on that orthonormal set would be at least $4(1/2)^2+(1/6)^2>1$.

If three faces of different colours form the rows of a grid, take each as the positive face of its prism. The three vectors have pairwise inner product $-1/2$ and hence sum to zero. Reversing the signs of a prism just negates its vector.

## 3. Why a second prism cannot have a face of degree four

Suppose $P$ has a face $W$ of degree four. Choose it positive and write $u=u_P$. By Section 1 the three further grids on $W$ use three distinct prisms of colour 1 and three distinct prisms of colour 2. Orient the faces as above and call their vectors $b_i,c_i$ for $1\le i\le3$. Then

$$
u+b_i+c_i=0,\qquad
\langle b_i,c_j\rangle=\begin{cases}
-1/2&i=j,\\
+1/2&i\ne j.
\end{cases} \tag{1}
$$

The second formula follows from $c_j=-u-b_j$ and orthogonality of the $b_i$. Each $b_i$ has used up all three possible absolute inner products of $1/2$ with colour 2, and likewise each $c_j$ with colour 1.

Suppose another prism of colour 0 has a face of degree four. Its vector $u'$ is orthogonal to $u$. It also uses two sets of three prisms in the other colours. Its set in colour 1 must intersect the first such set since there are just five prisms of that colour. By (1) this shared vector already determines the three prisms used in colour 2. Thus the two sets in colour 2 coincide. Reversing the argument, the sets in colour 1 coincide too.

The second face therefore gives a permutation $\pi$ pairing $b_i$ with $c_{\pi(i)}$, with possible changes of signs. If $\pi(i)=i$, the two signs must be the same to give inner product $-1/2$, forcing $u'=\pm u$. This is impossible, so $\pi$ is a three-cycle. The signs must now be opposite, giving

$$
u'=\pm(b_i-c_{\pi(i)})=\pm(u+b_i+b_{\pi(i)}).
$$

A three-cycle gives three different unordered pairs. Already the two unit vectors on the right corresponding to $\{1,2\}$ and $\{2,3\}$ are orthogonal, since

$$
\langle u+b_1+b_2,\ u+b_2+b_3\rangle=1-4\cdot\tfrac12+1=0.
$$

They cannot both equal $u'$ up to sign. Thus at most one of the five prisms has a face of degree four, giving a sum at most $2\cdot4+8\cdot3=32$. $\square$

## 4. Global consequence

For a parallel triple $S$ containing exactly one red line let $i,j$ be the degrees of the other two. Define

$$
D(S)=\begin{cases}
8-i-j & \text{exactly one red line},\\
-24 & \text{three red lines},\\
0 & \text{otherwise}.
\end{cases}
$$

Write $D_G$ for the sum of $D(S)$ over the two triples of $G$. Then

$$
\boxed{\sum_G D_G\ge0.}
$$

Each all-red triple contributes $-24$. Each of its three lines is the only red line of its parallel triple in each of its five remaining grids. The five terms sum to at least $5\cdot8-32=8$, giving at least 24 for the three lines together. No term is used twice because a red line is in at most one all-red triple and each contributing positive term has just one red line. Every remaining term is nonnegative.
