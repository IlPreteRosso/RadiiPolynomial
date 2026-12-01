# From the Lagrange fibre to the figure-eight endpoint

The marked data are the regenerated approximate branch at Fourier cutoff \(K=70\) and parameter degree \(N=20\). The coefficient state has ten rows \(a,\beta,\alpha,u_1,u_2,u_3,v_1,v_2,v_3,w\). Each row has bilateral indices \(k\) for Fourier time modes and \(n\) for Laurent parameter modes. The coefficients are even in \(n\), so parameter evaluation at \(e^{i\theta}\) gives a Chebyshev expansion in \(\cos\theta\). The norm sums the ten weighted coefficient norms, with weight \((11/10)^{|k|}\) and unit parameter weight. The closed state specifies the time support and reflection signs. The marked center is reconstructed from the supplied interval boxes by exact dyadic midpoint rounding. [CenterInput.lean](../../../RadiiPolynomial/Examples/Marchal/CenterInput.lean) defines the reader center as a finite sum. [InputAgreement.lean](../../../RadiiPolynomial/Examples/Marchal/Proof/Center/InputAgreement.lean) proves coordinate by coordinate that it equals the center used in the proof.

For each parameter, the lifted polynomial system uses \(u_3(0)=1\) and zero time mean of \(u_1\). Its scalar parameters \(\beta\) and \(\alpha\) are constant in time. They enter the first acceleration and the inverse-distance evolution as \(-\beta\) and \(-\alpha\), respectively. The inverse-distance normalization is \(w(0)^2 D(0)=1\), where \(D=(\Delta u_1)^2+(\Delta u_2)^2+a(\Delta u_3)^2\) and \(\Delta u=u(t)-u(t+4\pi/3)\). The physical return derives \(\alpha=\beta=0\) from these normalizations and the periodic equations. [FamilyResidual.lean](../../../RadiiPolynomial/Examples/Marchal/Proof/Family/FamilyResidual.lean)

Prove that a single state \(x\) in the closed coefficient space satisfies the following conditions. It lies in the open ball of radius \(10^{-6}\) about the regenerated center \(c\), with \(\|x-c\|\le 1/19{,}500{,}000\). Its evaluated coefficients \(x(\pi)\) equal the exact Lagrange fibre. The evaluated fibres satisfy
\[
\|x(\theta)-x(\psi)\|
 \le \left(\frac{3}{500}+20^2\|c\|\right)
      |\cos\theta-\cos\psi|
\qquad(\theta,\psi\in\mathbb R),
\]
with the sum of the ten weighted Fourier norms on each fibre. [Paper.lean](Paper.lean)

For each frequency \(0\le\Omega\le1\) choose \(\theta\) with \(\Omega=(1-\cos\theta)/2\). Equal cosines make the right side of the estimate zero, so the coefficient fibres and their real readbacks are independent of the representative. Since \(\cos\theta=1-2\Omega\), the fibres are Lipschitz in \(\Omega\) with constant \(2(3/500+20^2\|c\|)\). [`PhysicalPath.coefficient_lipschitz`](../../../RadiiPolynomial/Examples/Marchal/PhysicalPath.lean)

The amplitude \(a(\theta)\) is the real readback of row zero at time zero. Prove
\[
a(\theta)\ge \frac{573}{500}(1-\Omega).
\]
The physical position \(U\) and velocity \(V\) are the real readbacks of \(u\) and \(v\) with their third components multiplied by \(\sqrt{a(\theta)}\). They are \(2\pi\)-periodic and satisfy \(U_3(0)=\sqrt{a(\theta)}\).

Use three unit masses and gravitational constant one. Let \(\tau=4\pi/3\) and take the positions in rotating coordinates to be \(U(t)\), \(U(t+\tau)\) and \(U(t+2\tau)\). The frame has angular velocity \(-\Omega\) about the positive vertical axis. Its coordinates are obtained from inertial coordinates by applying the planar rotation through \(+\Omega t\). The periodic inverse-distance variable satisfies \(w(t)>9/50\) and \(w(t)^{-2}=\|U(t)-U(t+\tau)\|^2\) at every time. Since \(3\tau=4\pi\), shifting the distance identity gives the other two mutual distances, which are also positive. Set
\[
F(t)=w(t)^3\big(U(t+\tau)-U(t)\big)
     +w(t+2\tau)^3\big(U(t+2\tau)-U(t)\big).
\]
Prove that at every real time \(\dot U=V\) and
\[
\begin{aligned}
\dot V_1 &= \Omega^2 U_1-2\Omega V_2+F_1,\\
\dot V_2 &= \Omega^2 U_2+2\Omega V_1+F_2,\\
\dot V_3 &= F_3.
\end{aligned}
\]
The distance coefficient in the physical predicate is one because \(U\) already includes the vertical rescaling. [`RotatingFibre`](../../../RadiiPolynomial/Examples/Marchal/Proof/Family/Physical.lean)

At \(\Omega=1\) the exact marked fibre has \((u_1,u_2)=3^{-1/6}(\cos 2t,\sin 2t)\), \(u_3=\cos t\), and \(v=\dot u\). The remaining rows are \(a=\beta=\alpha=0\) and \(w=3^{-1/3}\), so the physical vertical coordinate vanishes. At \(\Omega=0\) the figure-eight endpoint has physical position and velocity in the \(yz\)-plane. The first lobe has positive height on the open interval \((-\pi/2,\pi/2)\). The second has negative height on \((\pi/2,3\pi/2)\). Each lobe has an injective half-open traversal with both ends at the origin. The images are related by reflection across the \(y\)-axis and meet only at the origin. The tangent vectors at the two passages through the origin, \(t=-\pi/2\) and \(t=\pi/2\), have nonzero determinant. Both endpoints belong to the same normalized branch.

The article’s Theorem 1.1 identifies the figure-eight choreography of Moore, Chenciner and Montgomery as a member of the Marchal family. The Lean goal here specifies the branch, center and endpoint properties given above. It uses the rotation convention (5), the rotating equations (7)–(8), the coefficient recurrence (28)–(33), and the continuation in §3. [Calleja, García-Azpeitia, Hénot, Lessard and Mireles James, arXiv:2406.17564v3](https://arxiv.org/html/2406.17564v3).
