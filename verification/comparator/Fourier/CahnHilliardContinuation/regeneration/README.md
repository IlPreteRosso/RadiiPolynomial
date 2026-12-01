# Regenerating the numerical inputs

To regenerate the center and finite inverse with Julia 1.12.7, instantiate the environment of this folder and pass a fresh output directory and the order:

~~~sh
out="$(mktemp -d)"
julia --project=. -e 'using Pkg; Pkg.instantiate()'
julia --project=. regenerate.jl "$out" 24
~~~

The frozen hex values are the inputs to the Lean validation; they are `center.hex` and `inverse.hex` beside `Numbers.lean`. [Table format](../../../../../RadiiPolynomial/Examples/Fourier/CahnHilliardContinuation/data/README.md) A newly generated center and inverse have their own table checks. The Julia code uses the public pinched continuation workflow and seed. [Author computation](https://github.com/OlivierHnt/ChebyshevContinuation.jl/tree/e168c47325492118e299c1cd36a36b0b72a81093).
