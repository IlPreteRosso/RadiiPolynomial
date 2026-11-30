# Breden and Hénot, arXiv:2609.22689v1, §4.1 (pinched chart).
using RadiiPolynomial, LinearAlgebra, Printf

BLAS.set_num_threads(1)
const K = 20
const N = length(ARGS) == 1 ? 16 : parse(Int,ARGS[2])
const S = evensym(Fourier(K, pi))
const P = Projection(S)
const C = Chebyshev(N) ⊗ Chebyshev(N)
const R = interval(367779)/exact(10)^9
const r = interval(411693)/exact(10)^10
const theta(s,t) = (t/10, 41 - (3/4)*(1+s)*(1-t*t))
f(v,c,beta) = Laplacian()*v + beta*(v-v^3-c)
df(v,beta) = Laplacian() + Multiplication(beta*(exact(1)-exact(3)*v^2))

# The parameter chart is entered exactly. Each positive Chebyshev index is
# stored as one Laurent coefficient. Thus 2T_1(t) has coefficient 1 at index 1.
c = Sequence(C, fill(interval(0.0), (N+1)^2))
b = zero(c)
c[(0,1)] = interval(1)/exact(20)
b[(0,0)] = interval(325)/exact(8)
b[(1,0)] = -interval(3)/exact(16)
b[(0,2)] = interval(3)/exact(16)
b[(1,2)] = interval(3)/exact(32)

seed = Sequence(S, [-0.1022666446473428; 0; 0.044213651292169816;
                    [0.5/5.6^k for k in 3:K]])
vgrid = Matrix{Sequence}(undef, N+1, N+1)
agrid = Matrix{LinearOperator}(undef, N+1, N+1)
for j in 0:N, i in 0:N
    ci, bi = theta(-cospi(i/N), -cospi(j/N))
    predictor = i>0 ? vgrid[i,j+1] : j>0 ? vgrid[1,j] : seed
    v, ok = newton(predictor) do w
        f(w,ci,bi), df(w,bi)
    end
    ok || error("Newton ($i,$j) failed")
    vgrid[i+1,j+1] = v
    agrid[i+1,j+1] = inv(P*df(v,bi)*P)
end
u = interval(real(to_coef(reverse(vgrid; dims=(1,2)),C)))
A = interval(real(to_coef(reverse(agrid; dims=(1,2)),C)))
out = first(ARGS)
mkpath(out)

# Record the exact binary64 points defining both polynomials.
dyadic(io,x) = print(io, string(reinterpret(UInt64, Float64(mid(x))),base=16,pad=16))
open(joinpath(out,"center.hex"),"w") do io
    for m in 0:N, n in 0:N, k in 0:K
        dyadic(io,u[(n,m,k)]); println(io)
    end
end
open(joinpath(out,"inverse.hex"),"w") do io
    for m in 0:N, n in 0:N, j in 0:K, i in 0:K
        dyadic(io,A[(n,m,i),(0,0,j)]); println(io)
    end
end

# Nonconstant branch control at the physical tip (-1/10,41). This is the
# k=2 coefficient at the first Newton sample, prior to interpolation.
@show vgrid[1,1][2]
flush(stdout)

# Apply the independent multiplicity (1 at zero, 2 otherwise) in every
# mode. For finite matrix columns divide by the spatial input multiplicity.
mult(k::Integer) = exact(k==0 ? 1 : 2)
mult(k::Tuple) = prod(mult.(k))
l1(a) = sum(abs(z)*mult(k) for (z,k) in zip(coefficients(a),indices(space(a))))
function l1operator(A)
    B=coefficients(A)
    rows=mult.(indices(codomain(A)))
    cols=mult.(indices(domain(A)))
    return maximum(sum(abs(B[i,j])*rows[i] for i in axes(B,1))/cols[j] for j in axes(B,2))
end

struct InverseTail <: AbstractDiagonalOperator end
RadiiPolynomial.getcoefficient(::InverseTail,
    (codom,i)::Tuple{SymmetricSpace{<:Fourier},Integer},
    (dom,j)::Tuple{SymmetricSpace{<:Fourier},Integer}) =
        i == j && i != 0 ? inv(-(frequency(dom)*exact(i))^2) : zero(frequency(dom))

# Use degenerate intervals at the decoding points. Re-create the spatial
# Fourier space with an enclosure of the mathematical frequency pi.
u = Sequence(space(u), interval.(mid.(coefficients(u))))
A = LinearOperator(domain(A), codomain(A), interval.(mid.(coefficients(A))))
# Y has degree at most 4N+2. The finite derivative defect only needs
# degree 3N+2, so use the faster power-of-two FFT for that pass.
C66 = Chebyshev(4N+2) ⊗ Chebyshev(4N+2)
C64 = Chebyshev(3N+2) ⊗ Chebyshev(3N+2)
# Radix-two transforms give narrower interval enclosures. The routines
# sample a larger grid and keep only the known coefficient support.
sizeY = nextpow(2,4N+2)+1
sizeZ = 81  # 160-point FFT, enough for parameter degree 74 at N=24
grid_size = (sizeY,sizeY)
cg = to_grid(c,grid_size)
bg = to_grid(b,grid_size)
ug = to_grid(u,grid_size)
Ag = to_grid(A,grid_size) .+ InverseTail()*(interval(I)-interval(P))
Y = l1(real(to_coef(Ag .* f.(ug,cg,bg), C66)))
@show Y
flush(stdout)
# Input columns 0..3K suffice by spatial bandwidth 2K.
Pq = interval(Projection(evensym(Fourier(3K,pi))))
grid_z = (sizeZ,sizeZ)
ug=to_grid(u,grid_z)
bg=to_grid(b,grid_z)
Ag=to_grid(A,grid_z) .+ InverseTail()*(interval(I)-interval(P))
Zhead = l1operator(real(to_coef(Pq .- Ag .* (df.(ug,bg) .* Pq),C64)))
normu = l1(u)
normb = l1(b)
normA = max(l1operator(A),one(normu)/(interval(pi)^2*exact(K+1)^2))
Ztail = normb*(exact(1)+exact(3)*normu^2)/(interval(pi)^2*exact(K+1)^2)
Z = max(Zhead,Ztail)
W = exact(3)*normb*normA*(exact(2)*normu+R)
margin = Y+(Z-exact(1))*r+W*r^2/exact(2)
rate = Z+W*r
@show normu normb normA Zhead Ztail Z W margin rate
open(joinpath(out,"bounds.txt"),"w") do io
    for (k,j) in pairs((; Y, Z, W, Zhead, Ztail, normu, normb, normA, margin, rate))
        println(io,k,"=",repr(inf(j)),",",repr(sup(j)))
    end
end
all(isguaranteed,(Y,Z,W,margin,rate)) || error("a bound lost its interval guarantee")
if sup(margin)<0 && sup(rate)<1
    println("PASS selected radius")
else
    enlarged = interval(2)/exact(10)^4
    margin2 = Y+(Z-exact(1))*enlarged+W*enlarged^2/exact(2)
    rate2 = Z+W*enlarged
    @show enlarged margin2 rate2
    sup(margin2)<0 && sup(rate2)<1 || error("radii gate failed")
    println("PASS enlarged radius")
end
