# Extending a retained reading

At `01100` Dido holds a point answer about $11/8$. After Eve writes `1`, Alice can give the correct five-bit answer `01111` about $89/64$. If Dido also tied a numerical mark **before** that bit, she can ask how far the marker has advanced **from that mark**. I recommend testing the arrival and that measured difference together. The release already measures from a pre-bit tie. Adding the point check asks whether one construction can supply both readings. [Point-answer baseline](POINT-VS-CONTINUATION.md) · [Release chronology](CHASE-HANDOFF.md#follow-one-release-on-input-01)

## Who has the scale?

At a known root write $x=1+j/2^n$ and $h=2^{-n}$. The descriptive state updates as

$$
(x,h)\ \xrightarrow{\ b\ }\ (x+bh/2,h/2).
$$

Zero padding preserves the point query. It changes the width from $1/8$ at `011` to $1/32$ at `01100`, so appending a bit does not descend to an operation on point names identified by coordinate alone.

- **Alice and the gate.** Alice has $(j,n)$ throughout the diagnostic and can answer after the bit. In the release runner, the gate sees the current layer and control state before the bit. The transition and charge also see the incoming bit. Starting at layer zero gives the producer $n$ directly. The address available to that producer depends on its particular machine. [Reader inputs](formal/Arithmetic/Reader.lean#L6) · [Gate and update](formal/Arithmetic/Release.lean#L44)
- **Geometry.** The two endpoints of a native cell give its width by subtraction. In the known-root half-plane chart the full mark is $(j/2^n,2^{-n})$, so even its height gives the width. The full turned point can be turned back by $z\mapsto-1/z$. Projecting to the single native coordinate $1+j/2^n$ discards this height. [Native chart and turn](formal/Arithmetic/TurnedMarks.lean#L8) · [Finite point mark](formal/Arithmetic/ReadingPair.lean#L7)
- **A later receiver.** `Release.Event` has a depth internally. `Release.run` sends the difference and the pulse horizon. Its output has no layer field or channel back to Alice. A receiver following the input can count bits. A known single-layer gate discloses the release depth. In the live diagnostic Alice can use her retained depth in her reply. Access to her state after a detached delivery would need its own channel. The collision belongs to the projection onto $(11/8,0)$ alone. [Event and projected record](formal/Arithmetic/Release.lean#L11) · [What the receiver gets](formal/Arithmetic/Release.lean#L57)

## What Alice can compute on request

For the dyadic $x=a/2^n\in[1,2)$ and a request for $p\ge1$ digits, set $T=2^p$. The unique $p$-bit index $k=\lfloor T\log_2 x\rfloor$ satisfies

$$
2^{nT+k}\le a^T<2^{nT+k+1}.
$$

Dividing by $2^{nT}$ and taking $\log_2$ gives $k\le T\log_2 x<k+1$, with $0\le k<T$. The integer algorithm takes the bit length of $a^T$, subtracts $1+nT$, and writes $k$ in exactly $p$ places, including leading zeros. One program answers successive, previously unannounced finite requests at old or new named points. Its registers and running time can grow with each request. For a rational ratio $u/v\in[1,2)$ the same comparisons use $2^k v^T$ and $2^{k+1}v^T$. On the path to $\sqrt2$ this still answers each finite point request, even as the first digit for all completions remains uncertified. [Maintained power comparison](formal/Arithmetic/Pulse.lean#L180) · [Word of an exact rational ratio](formal/Arithmetic/RatioRecord.lean#L96) · [Boundary control](POINT-VS-CONTINUATION.md#the-continuation-at-the-boundary)

Write $x'=x+bh/2$ and $r=x'/x=1+bh/(2x)$. For Landfall’s $\varepsilon(x-1)=\log_2 x-(x-1)$, the correction needed on this step is $\Delta\varepsilon=\log_2 r-bh/2$. A zero leaves both the point and its residual fixed. Both rows start at the same residual, $\log_2(11/8)-3/8$, and the same five-bit point word `01110`. [Manuscript definition](https://github.com/Protonk/SlideRule/blob/f484071d8f1e3323ba36beec2e19222b0e84bef8/landfall/LANDFALL.md?plain=1#L42-L48) · [Native step](formal/Arithmetic/LastBit.lean#L8) · [Residual on a taken step](formal/Arithmetic/ReadingPair.lean#L14)

| History after `1` | $x'$ | $r$ | $\Delta\varepsilon$ | Point word at $x'$ | Word of $\log_2 r$ |
| --- | --- | --- | --- | --- | --- |
| `0111` | $23/16$ | $23/22$ | $\log_2(23/22)-1/16$ | `10000` | `00010` |
| `011001` | $89/64$ | $89/88$ | $\log_2(89/88)-1/64$ | `01111` | `00000` |

The first correction exceeds the second. Their difference is $\log_2(92/89)-3/64>0$, as $92^{64}>8\cdot89^{64}$. If the retained construction represents a native log reading by its exact rational input, Alice can send $r$ after the bit and Dido can multiply the retained $x$ by $r$. This extends the rational register to $x'$. Keeping $x$ and the factor $r$ supplies every finite reference word at either endpoint or on the displacement. An issued numerical piece has its own measured value. [Ratio at the actual marks](formal/Arithmetic/Pulse.lean#L151) · [Reading a product of retained ratios](formal/Arithmetic/RatioRecord.lean#L102)

## Measure from the mark Dido tied

**Proposed numerical use.** Fix a precision $p$ for the measured test. On the two tapes offer five pulses at layers three and five. Dido ties the actual lifted dyadic reading $q$ before Eve chooses the bit. On the longer tape a zero consumes the layer-three offer. The numerical register holds its value through both zeros, and Dido ties it again at layer five. On an armed one Alice sends her fresh point word and a dyadic advance $s$. Dido adds $s$ to the held reading, obtaining $q'$, and reads the arrival and the difference $q'-q$. A verifier following the same bits from the known root computes the two native words independently. The original `0` at `011` remains a point digit. Placing and adding dyadic marks are explicit operations in this trial. [Pre-bit tie and post-bit endpoints](formal/Arithmetic/Release.lean#L124) · [Existing relative-word test](formal/Arithmetic/Pulse.lean#L164)

Let $C_p(z)$ be the half-open cell of width $2^{-p}$ named by the first $p$ bits of $z\in[0,1)$. From the actual tie, the allowable arrivals are exactly

$$
C_p(\log_2 x')\ \cap\ \bigl(q+C_p(\log_2 r)\bigr).
$$

Alice computes the two cells by integer arithmetic. On a moving step she chooses the midpoint of their overlap. Its difference from her own current reading is the advance $s$. She can maintain that reading alongside the address or recompute it from $(j,n)$ by her fixed calculation. Either method extends Dido’s register when the advance is applied to the actual tie. In the release update $q+bh/2+w$, the corresponding charge is the rational $w=s-bh/2$. Dido measures the two readings on that run. [Installed update](formal/Arithmetic/Release.lean#L34)

Starting at zero, this procedure places $21/64$ at `01` and $59/128$ at `011`. Both zeros in `01100` hold that very reading.

| Tied at | Held $q$ | Advance sent $s$ | Arrival $q+s$ | Five arrival bits | Five measured bits |
| --- | --- | --- | --- | --- | --- |
| `011` | $59/128$ | $17/256$ | $135/256$ | `10000` | `00010` |
| `01100` | $59/128$ | $5/256$ | $123/256$ | `01111` | `00000` |

**What the choice of mark commits.** Always placing the lower endpoint gives the same five-bit point answers on both tapes. On `011001` it moves from $14/32$ to $15/32$ and its measured $1/32$ reads `00001`. Every correct `01111` arrival is at least $15/32$, while every `00000` displacement from that tie ends strictly below $15/32$. Even a freely chosen real arrival cannot pass both checks from $14/32$. The point word alone never required placing its lower endpoint. The midpoint run chose its earlier mark before Eve’s choice and passes with the actual operand intact.

This placement works at every finite prefix for one fixed test precision. In units of $2^{-p}$, let $i,j,k$ be the cell indices of the old native reading, new native reading and increment. Since the first and third readings add to the second, $j=i+k$ or $i+k+1$. Write the held mark in these units as $i+t$, $0\le t<1$. In the first case the overlap is $[j+t,j+1)$. In the second it is $[j,j+t)$. Both have positive width when the old mark is interior. At the root $q=0$ and the first moving step has $j=k$. Each midpoint of a positive overlap is dyadic and interior to the new point cell. Induction gives the stated procedure with every zero preserving the mark. A first-release runner observes it up to the first accepted offer. Point requests at other precisions are still answered independently.

This induction measures from the immediately preceding mark. Keeping the `011` tie through `01111` adds a measurable total. The original procedure misses a carry there. The same two earlier placements admit a repair and further continuation. [Measuring again from an older mark](RETAINED-MARKS.md)

## What the maintained gate actually delivers

The existing `ReleaseRegister.fullGate` arms only at layer five. With `SixBit.register false false` and zero charges, `0111` gives no delivery. On `011001` Dido ties the affine reading $3/8$ and records $25/64$ after the bit. The receiver gets $(1/64,5)$. Its measured length and the native $\log_2(89/88)$ both begin `00000`, as the gate promises. Adding the measured $1/64$ to the retained $3/8$ reproduces the actual arrival. Adding the native length would overshoot it, since $89^{64}>2\cdot88^{64}$. The gate’s actual endpoint difference distinguishes the operands even with the point, scale and native ratio all known. The two simultaneous checks and the dyadic addition above are the proposed extension. Applying a numerical advance to a physical marker at a scored encounter remains a separate operation. [Five-pulse soundness](formal/Arithmetic/ReleaseRegister.lean#L55) · [Owner’s follow-up](OPEN-QUESTIONS.md#what-may-consume-the-digit-kept-at-011)

## Verification

This continues `891eee94d30d76fa12de901c5e4fd32b9402b0e6`, based on `main` `ee703a7e57e7767ccd567e2ee9df40e9552ac655`. The two histories and the general equivalence for a finite point word were supplied from the external discussion as paper arithmetic. The maintained declarations linked above concern their stated readers and gates.

The new scratch theorem `pointIndex_bounds` verifies the integer algorithm’s two bounds for arbitrary precision. `overlap_iff` checks the positive-width criterion in cell units under the two possible carries. `placed_trace` runs the rational midpoint procedure from the root on both tapes. `five_bit_indices` and `correction_comparisons` check the exact native comparisons, and `affine_tie` and `affine_deliveries` check the existing gate on these inputs. The file typechecked against the compiled imports of the base. The induction giving success along every finite tape is a paper argument here. To reproduce after the maintained build, run from `formal/`. [Scratch source](experiments/retained-reading/Extension.lean) · [Build instructions](README.md#reproduce-the-lean-passes)

```sh
lake env lean ../experiments/retained-reading/Extension.lean
```
