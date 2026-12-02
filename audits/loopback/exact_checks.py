# Loopback audit of a02d4ca: independent checks of the reported tables and counterexamples.
# Pulse words use exact integer and rational arithmetic. The last block prints floating-point
# shares for orientation only. Run with `python3 audits/loopback/exact_checks.py`.
from fractions import Fraction as F

def native_word(r: F, k: int):
    """k pulses of log2(r) mod 1, by exact rational squaring; r>0 rational."""
    assert r > 0
    while r >= 2: r /= 2
    while r < 1: r *= 2
    out = []
    for _ in range(k):
        r = r*r
        if r >= 2: out.append(1); r /= 2
        else: out.append(0)
    return tuple(out)

def phase_word(z: F, k: int):
    """k doubling pulses of rational phase z mod 1."""
    z = z - (z.numerator // z.denominator)
    out = []
    for _ in range(k):
        z *= 2
        if z >= 1: out.append(1); z -= 1
        else: out.append(0)
    return tuple(out)

X, Y = F(7,6), F(5,4)
def native(m,n,k): return native_word(X**m * Y**n, k)
def reuse(L,k,a,b):
    return all(phase_word(m*a+n*b,k)==native(m,n,k)
               for m in range(L+1) for n in range(L+1) if 1<=m+n<=L)

print("== share separation: 7^11 < 2^23*3^5 :", 7**11 < 2**23*3**5, "; 2^16*3^6 < 5^11 :", 2**16*3**6 < 5**11)
print("   (7/6)^11 < (4/3)^6:", F(7,6)**11 < F(4,3)**6, " (3/2)^6 < (5/4)^11:", F(3,2)**6 < F(5,4)**11)

print("== native rows (two pulses), counts (m,n):")
for t in (1,2,3):
    print("  ", [(t-n,n,"".join(map(str,native(t-n,n,2)))) for n in range(t+1)])
print("== handoff table columns: original (1/8,3/8), repair (3/16,5/16), repair (7/32,10/32)")
for (m,n) in [(1,0),(0,1),(2,0),(1,1),(0,2),(3,0),(2,1),(1,2),(0,3)]:
    row=[ "".join(map(str,native(m,n,2))) ]
    for a,b in [(F(1,8),F(3,8)),(F(3,16),F(5,16)),(F(7,32),F(10,32))]:
        row.append("".join(map(str,phase_word(m*a+n*b,2))))
    print("  ",(m,n),X**m*Y**n,row)

print("== least common dyadic precision")
for L in (2,3):
    for p in range(0,7):
        sols=[(i,j) for i in range(2**p) for j in range(2**p) if reuse(L,2,F(i,2**p),F(j,2**p))]
        print(f"   L={L} p={p}: {len(sols)} solutions", sols[:6])
        if sols: break
print("   (7/32,10/32) through larger budgets at k=2:", [L for L in range(1,13) if reuse(L,2,F(7,32),F(10,32))])
print("   (3/16,5/16) budgets passing at k=2:", [L for L in range(1,8) if reuse(L,2,F(3,16),F(5,16))])

print("== rational repetition (paper): least n with first pulse of n*b != native n*y")
for b in [F(3,8),F(5,16),F(1,3),F(21,65),F(329,1022)]:
    n=1
    while phase_word(n*b,1)==native(0,n,1): n+=1
    print(f"   b={b}: n={n}, delivered {phase_word(n*b,1)}, native {native(0,n,1)}")
# paper recipe: q with q*b integer, alpha={q*y}, t=1 if alpha>=1/2 else ceil(1/(2 alpha)); check n=t*q fails
import math
for b in [F(3,8),F(5,16),F(1,3)]:
    q=b.denominator
    # alpha >= 1/2  <=>  first pulse of q*y is 1
    t=1
    while native(0,t*q,1)!=(1,): t+=1   # least t with {t*alpha} in [1/2,1) given t*alpha<1 is the recipe's t or smaller
    print(f"   recipe-style b={b}: q={q}, t={t}, n={t*q}: delivered {phase_word(t*q*b,1)} native {native(0,t*q,1)}")

print("== finite budgets (paper): round x,y down to 2^-p; least p working, by brute force on floor")
def floor_log2_scaled(r: F, p: int):
    """floor(2^p * log2 r) for 1<=r<2, exact: read p pulses."""
    w=native_word(r,p); v=0
    for bit in w: v=2*v+bit
    return v
for L,k in [(2,2),(3,2),(4,2),(5,3),(8,4)]:
    for p in range(1,40):
        a=F(floor_log2_scaled(X,p),2**p); b=F(floor_log2_scaled(Y,p),2**p)
        if reuse(max(1,L),max(2,k),a,b):
            print(f"   L={L},k={k}: rounding down works at p={p}: a={a}, b={b}"); break

print("== deeper gate: words of 9/8 and 11/10 by horizon; first horizon where they differ")
for k in range(1,8):
    print("   k",k,"".join(map(str,native_word(F(9,8),k))),"".join(map(str,native_word(F(11,10),k))))
print("   triple first pulse:", native_word(F(9,8)**3,1), native_word(F(11,10)**3,1), "| 13/12:", native_word(F(13,12)**3,1), "15/14:", native_word(F(15,14)**3,1))
print("   all four layer-two two-pulse words:", [ "".join(map(str,native_word(F(2*N+1,2*N),2))) for N in (4,5,6,7)])
print("   unrestricted source, latest: fibers {00,10}->(9/8,13/12), {01,11}->(11/10,15/14); horizon-3 words:",
      [ "".join(map(str,native_word(F(2*N+1,2*N),3))) for N in (4,6,5,7)])
print("   delivered 3/16,1/8: two-pulse words", phase_word(F(3,16),2), phase_word(F(1,8),2), " triple first pulse", phase_word(F(9,16),1), phase_word(F(3,8),1))
print("   five-pulse candidates 11/64, 1/8:", phase_word(F(11,64),5), phase_word(F(1,8),5), " triple first pulse", phase_word(F(33,64),1), phase_word(F(3,8),1))

print("== layer one, one pulse: words", native_word(X,1), native_word(Y,1), " pair first pulse", native_word(X*X,1), native_word(Y*Y,1))
print("== shares for other departures containing J=[1/2,1): (W,a) -> (r_I, r_J) ; share = log r_I / log r_J")
import math
for W,a in [(1,F(0)),(1,F(1,2)),(2,F(0)),(2,F(-1)),(4,F(0)),(4,F(-3))]:
    s=lambda t: 1+(t-a)/W
    rI=s(F(3,4))/s(F(1,2)); rJ=s(F(1))/s(F(1,2))
    print(f"   W={W}, a={a}: r_I={rI}, r_J={rJ}, share≈{math.log(rI)/math.log(rJ):.6f}")
print("   J's own rooted share log2(3/2) ≈", math.log2(1.5))

print("== deeper gate, first pulse over every combination of up to three pieces (m from 00, n from 01)")
A, B = F(9,8), F(11,10)
for d0, d1 in [(F(3,16), F(1,8)), (F(3,16), F(1,16))]:
    bad = [(m, n) for m in range(4) for n in range(4) if 1 <= m+n <= 3
           and phase_word(m*d0+n*d1, 1) != native_word(A**m * B**n, 1)]
    sound = phase_word(d0, 2) == native_word(A, 2) and phase_word(d1, 2) == native_word(B, 2)
    print(f"   deliveries ({d0}, {d1}): two-pulse sound {sound}; failing counts {bad}")
