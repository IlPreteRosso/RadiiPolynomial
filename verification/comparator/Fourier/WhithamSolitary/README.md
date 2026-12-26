# Two Whitham solitary wave profiles

[Paper.lean](Paper.lean) imports the prescribed Fourier equations, trace-corrected numerical centers, and physical observations. [Challenge.lean](Challenge.lean) leaves their proof open. [Solution.lean](Solution.lean) consumes the maintained proof under the same reader interface.

Cadiot’s Theorems 4.7 and 4.8 concern a gravity wave at $(T,c)=(0,11/10)$ and a capillary wave at $(T,c)=(3,4/5)$. Their graph lifts use $4/π²$ and $3$, respectively. For each parameter pair, the public theorem gives a continuous even profile on the real line that tends to zero at infinity. Its spectrum satisfies the Whitham equation in Fourier variables and its inverse Fourier transform is the profile. The uniform errors against the encoded centers are at most $8/10^6$ and $12/10^6$. At the origin the gravity profile exceeds $3/20$ and the capillary profile is below $-3/10$, giving a separation greater than $9/20$. [Manuscript](https://arxiv.org/pdf/2403.18718v3) · [Archived author data](https://github.com/matthieucadiot/WhithamSoliton.jl/tree/484c86928507880e545badce79be2f88fa818036)

Inside the proof, the zeros lie in graph-norm balls of radii $4/10^7$ and $3/2500000$ about the encoded centers. The manuscript reports graph radii of $5.72 × 10^{-9}$ and $9.7 × 10^{-7}$. The public theorem states the uniform physical errors above. Uniqueness, a sign on the whole line, monotonicity, smoothness beyond continuity, and a decay rate are outside its statement.

In the example namespace `RadiiPolynomial.Examples.Fourier.WhithamSolitary.WhithamCompact`, the declarations `matrix_entry` and `column_major_in_bounds` describe the compact storage. The reader checks `gravity_decode_shape` and `capillary_decode_shape` verify decoding and dimensions. The existence proof accepts any table satisfying its operator inequalities and has no dependency on those two checks.

The default Comparator profile permits `propext`, `Classical.choice`, and `Quot.sound`. For the pinned numerical proof, `config-v4.37.1-native-opt-in.json` lists the additional finite checks and uses `ChallengeNative.lean` to load their declarations.

Lean 4.37.1 compiled the reader challenge and solution separately, as copies in which the import names of the reader modules differ and the readback commands are appended. The public theorem and solution have matching types and axiom lists. The external Comparator command was not run.

To reproduce the Lean module checks, run these commands from the repository root:

```sh
lake build RadiiPolynomial.Examples.Fourier.WhithamSolitary.Face
reader="$PWD/verification/comparator/Fourier/WhithamSolitary"
objects="$(mktemp -d)"
lake env sh -ec '
  for module in Paper Challenge ChallengeNative Solution; do
    LEAN_PATH="$1:$LEAN_PATH" lean -R "$2" -o "$1/$module.olean" "$2/$module.lean"
  done
' sh "$objects" "$reader"
```
