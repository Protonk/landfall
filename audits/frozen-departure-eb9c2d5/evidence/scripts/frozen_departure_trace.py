#!/usr/bin/env python3
"""Executable trace of the frozen-departure play. Audit scratch, exact arithmetic.

Usage: python3 -B frozen_departure_trace.py <landfall-checkout>

The issue, the numerical peg and Eve's right motion are produced by the
repository's own functions, imported unchanged from
<checkout>/experiments/benford-extract:

    refinement.issue_01            the midpoint-fit release on `01`
    refinement.correct_midpoint    the half-cell correction register (625/576 at scale 4)
    pulse_feedback.measured_peg    the doubled register 81/16 at scale 4
    pulse_feedback.execute_motion  Eve's cell walk from 5/4 to 3/2 on her partition

Everything after the arrival (policies, verdicts, ledgers) is defined here.
A `Reading(power, scale)` stands for the lifted length log2(power)/scale turns.
All comparisons are integer comparisons of rational powers. Decimal values are
printed for orientation only and never decide a verdict.
"""
import math
import random
import sys
from fractions import Fraction as Q
from pathlib import Path

checkout = Path(sys.argv[1]).resolve()
sys.path.insert(0, str(checkout / "experiments" / "benford-extract"))

from rational_fit import Reading  # noqa: E402
from refinement import add_lengths, correct_midpoint, issue_01, recover_cell_ratio  # noqa: E402
from pulse_feedback import (execute_motion, measured_peg, observe_gap, prepare,  # noqa: E402
                            run as feedback_run, select_correction)

ZERO = Reading(Q(1), 1)
ONE = Reading(Q(2), 1)


# ---------------------------------------------------------------- exact helpers
def cmp_len(a, b):
    """Sign of a-b for two lifted readings."""
    x, y = a.power ** b.scale, b.power ** a.scale
    return (x > y) - (x < y)


def floor_log2(q):
    e = q.numerator.bit_length() - q.denominator.bit_length()
    return e - 1 if q < Q(2) ** e else e


def frac(reading):
    """The representative in [0,1) of a lifted reading."""
    turns_ = floor_log2(reading.power) // reading.scale
    return Reading(reading.power / Q(2) ** (reading.scale * turns_), reading.scale)


def same_point(a, b):
    """Equality on the circle R/Z."""
    return frac(a.minus(b)).power == 1


def dyadic(m, h):
    return Reading(Q(2) ** m, 1 << h)


def rational_turns(x):
    x = Q(x)
    return Reading(Q(2) ** x.numerator, x.denominator)


def approx(reading):
    p = reading.power
    return (math.log2(p.numerator) - math.log2(p.denominator)) / reading.scale


def show(reading):
    p = reading.power
    if max(p.numerator.bit_length(), p.denominator.bit_length()) <= 48:
        return f"({p} @ {reading.scale}) ~{approx(reading):.6f}"
    return f"(<{max(p.numerator.bit_length(), p.denominator.bit_length())}-bit power> @ {reading.scale}) ~{approx(reading):.6f}"


def bits_of(*readings):
    return max(max(r.power.numerator.bit_length(), r.power.denominator.bit_length()) for r in readings)


def partition(*inner):
    return tuple(sorted({Q(1), Q(2), Q(3, 2), *map(Q, inner)}))


# ------------------------------------------------- supported prefix (repository)
issue = issue_01()
piece = issue.piece
PROMISE = piece.promised_word()
REREAD = piece.length.word(4)
peg, peg_ratio = measured_peg(piece)
DELTA = correct_midpoint(piece, recover_cell_ratio(piece)).correction
TARGET6 = peg.word(6)

assert (piece.length.power, piece.length.scale, piece.horizon) == (Q(9, 4), 4, 3)
assert (PROMISE, REREAD) == ("010", "0100")
assert (peg.power, peg.scale, peg_ratio) == (Q(81, 16), 4, Q(3, 2))
assert (DELTA.power, DELTA.scale) == (Q(625, 576), 4)
assert same_point(add_lengths(piece.length, piece.length), peg)
# 1/64 < delta < 1/32 < d0, and delta is not dyadic at any depth tested below
assert cmp_len(dyadic(1, 6), DELTA) < 0 < cmp_len(dyadic(1, 5), DELTA)
assert cmp_len(DELTA, piece.length) < 0 and cmp_len(piece.length, ONE) < 0


def floor_delta(h):
    """Largest m with m/2^h <= delta."""
    m = int(approx(DELTA) * (1 << h))
    while cmp_len(dyadic(m, h), DELTA) > 0:
        m -= 1
    while cmp_len(dyadic(m + 1, h), DELTA) <= 0:
        m += 1
    return m


# ------------------------------------------------------------------- policies
# A program is a list of (sign, Reading) commands. Each command is one slot of
# continuous motion at constant speed. A fixed policy's program is built here,
# before any partition exists. A state-dependent policy is one fixed function of
# the retained operands (actual arrival, peg, issued piece).
def fixed(name, program, needs):
    return {"name": name, "build": lambda arrival: program, "needs": needs, "fixed_scalar": True}


def operand(name, build, needs):
    return {"name": name, "build": build, "needs": needs, "fixed_scalar": False}


H = 12
LOW, HIGH = dyadic(floor_delta(H), H), dyadic(floor_delta(H) + 1, H)
POLICIES = [
    fixed("none (score at the arrival)", [], "nothing"),
    fixed("sweep 1/128 (FEEDBACK open loop)", [(+1, dyadic(1, 7))], "dyadic actuator"),
    fixed("sweep 1/64 (dyadic, below delta)", [(+1, dyadic(1, 6))], "dyadic actuator"),
    fixed(f"sweep {floor_delta(H)}/2^{H} (largest depth-{H} dyadic <= delta)", [(+1, LOW)], "dyadic actuator"),
    fixed("sweep delta = (625/576 @ 4)", [(+1, DELTA)], "register actuator for the half-cell correction"),
    fixed(f"sweep {floor_delta(H) + 1}/2^{H} (least depth-{H} dyadic > delta)", [(+1, HIGH)], "dyadic actuator"),
    fixed("sweep 1/32 (dyadic)", [(+1, dyadic(1, 5))], "dyadic actuator"),
    fixed("replay the issued piece once (9/4 @ 4)", [(+1, piece.length)], "register actuator for the issued piece"),
    operand("compose reversed arrival with peg", lambda arrival: [(+1, frac(peg.minus(arrival)))],
            "arrival and peg as operands of one composition"),
    operand("undo the motion that ran, then replay the piece",
            lambda arrival: [(-1, arrival.minus(piece.length)), (+1, piece.length)],
            "the executed motion as a reversible operand, and the issued piece"),
    operand("8-pulse gap report -> dyadic advance (FEEDBACK)",
            lambda arrival: [(+1, select_correction(observe_gap(arrival, peg, 8)))],
            "observer holding arrival and peg; only its 8-bit word reaches the controller"),
]


def execute(arrival, program):
    """Run a program from the actual arrival against the stationary peg."""
    position, travel, contact = arrival, ZERO, None
    for index, (sign, command) in enumerate(program):
        assert cmp_len(ZERO, command) <= 0 and cmp_len(command, ONE) < 0
        ahead = frac(peg.minus(position)) if sign > 0 else frac(position.minus(peg))
        if contact is None and cmp_len(ahead, command) <= 0:
            where = "initial" if (index == 0 and ahead.power == 1) else (
                "final" if (index == len(program) - 1 and cmp_len(ahead, command) == 0) else "interior")
            contact = (where, add_lengths(travel, ahead))
        position = add_lengths(position, command) if sign > 0 else position.minus(command)
        travel = add_lengths(travel, command)
    if not program and same_point(position, peg):
        contact = ("initial", ZERO)
    return position, travel, contact


def play(policy, vertices):
    arrival = execute_motion(piece, vertices)              # Eve's motion, repository code
    gap = peg.minus(arrival)
    assert cmp_len(ZERO, gap) <= 0 and cmp_len(gap, DELTA) <= 0
    program = policy["build"](arrival)
    end, travel, contact = execute(arrival, program)
    return {
        "arrival": arrival, "gap": gap, "program": program, "end": end, "travel": travel,
        "contact": contact,
        "at_arrival": same_point(arrival, peg),
        "closed": contact is not None,
        "open_start": contact is not None and contact[0] != "initial",
        "open_end": contact is not None and contact[0] != "final",
        "terminal": same_point(end, peg),
        "past": cmp_len(frac(end.minus(peg)), ZERO) > 0 and cmp_len(frac(end.minus(peg)), Reading(Q(2), 2)) < 0,
        "word_before": arrival.word(6), "word_after": end.word(6),
        "commanded_within_delta": cmp_len(travel, DELTA) <= 0,
        "to_contact_within_delta": contact is not None and cmp_len(contact[1], DELTA) <= 0,
    }


FAMILY = [
    ("coarse {3/2}", partition()),
    ("{65/64, 3/2}", partition(Q(65, 64))),
    ("{9/8, 3/2}", partition(Q(9, 8))),
    ("{7/6, 3/2}", partition(Q(7, 6))),
    ("{19/16, 3/2}", partition(Q(19, 16))),
    ("{11/8, 3/2}", partition(Q(11, 8))),
    ("{9/8, 11/8, 3/2, 7/4}", partition(Q(9, 8), Q(11, 8), Q(7, 4))),
    ("{9/8, 5/4, 3/2}", partition(Q(9, 8), Q(5, 4))),
    ("inserted {5/4, 3/2}", partition(Q(5, 4))),
]


def yn(flag):
    return "yes" if flag else "no "


# ------------------------------------------------------- part A: one full trace
def trace(label, vertices, policy):
    print(f"--- trace on Eve's choice {label}, policy: {policy['name']}")
    r = issue.knots
    print(f"  1 install   Alice's midpoint fit on {tuple(map(str, issue.partition))}; root register "
          f"{r.first.reading.power} @ {r.first.reading.scale}; gate offers 3 pulses before bits 0 and 1")
    print(f"  2 tie       Dido ties the reading {r.first.reading.power} at x={r.first.x} before the bit")
    print(f"  3 bits 0,1  the armed 1 moves the cursor to x={r.last.x}, reading {r.last.reading.power}")
    print(f"  4 release   ({piece.length.power} @ {piece.length.scale}, horizon {piece.horizon}); "
          f"promise {PROMISE}; four-pulse reread {REREAD}; the runner stops")
    print("    ......... supported prefix ends; every later line uses an experimental grant")
    print(f"  5 peg       double the issued register: {peg.power} @ {peg.scale} (ratio {peg_ratio}); "
          f"six-pulse target {TARGET6}; held stationary")
    print(f"  6 policy    fixed now, before the partition: {policy['name']} (needs: {policy['needs']})")
    out = play(policy, vertices)
    print(f"  7 Eve       installs {tuple(map(str, vertices))}; right motion 5/4 -> 3/2 from the issued mark")
    print(f"              arrival {show(out['arrival'])}; forward gap to peg {show(out['gap'])}")
    observation = (PROMISE, piece.length.power, piece.length.scale, piece.horizon, peg.power, peg.scale)
    print(f"  8 decision  read by the controller: {tuple(map(str, observation))}")
    for sign, command in out["program"]:
        print(f"  9 move      {'forward ' if sign > 0 else 'backward'} {show(command)} in one continuous slot")
    if not out["program"]:
        print("  9 move      none")
    where = "none" if out["contact"] is None else f"{out['contact'][0]}, after travel {show(out['contact'][1])}"
    print(f" 10 score     contact at arrival={yn(out['at_arrival'])} contact in closed slot={yn(out['closed'])} "
          f"({where})")
    print(f"              occupancy at final tick={yn(out['terminal'])} ends past peg={yn(out['past'])} "
          f"six-pulse before/after={out['word_before']}/{out['word_after']} (target {TARGET6})")
    print(f"              ledger: commands={len(out['program'])} commanded travel {show(out['travel'])} "
          f"within delta={yn(out['commanded_within_delta'])} travel to contact within delta="
          f"{yn(out['to_contact_within_delta'])}")
    return observation


print("== A. One play in execution order ==")
print(f"delta = {show(DELTA)}   d0 = {show(piece.length)}   T = {show(peg)}")
sweep32 = POLICIES[6]
obs = {trace(label, vertices, sweep32) for label, vertices in (FAMILY[0], FAMILY[-1])}
assert len(obs) == 1
print("the controller's reading at the decision is identical on both runs")

# ------------------------------------------- part B: policies x Eve's choices
print()
print("== B. Each policy against every listed choice of Eve ==")
print("columns: A contact at arrival | C contact somewhere in the closed slot | O0 same, slot open at its start")
print("         O1 same, slot open at its end | E occupancy at the final tick | W six-pulse word at the final tick")
print("         cmd commanded travel <= delta | hit travel up to first contact <= delta")
summary = {}
for policy in POLICIES:
    print(f"policy: {policy['name']}")
    rows = []
    for label, vertices in FAMILY:
        out = play(policy, vertices)
        rows.append(out)
        where = "-" if out["contact"] is None else out["contact"][0]
        print(f"   {label:24} gap~{approx(out['gap']):.6f} A={yn(out['at_arrival'])} C={yn(out['closed'])} "
              f"O0={yn(out['open_start'])} O1={yn(out['open_end'])} E={yn(out['terminal'])} "
              f"W={yn(out['word_after'] == TARGET6)} cmd={yn(out['commanded_within_delta'])} "
              f"hit={yn(out['to_contact_within_delta'])} contact={where} travel~{approx(out['travel']):.6f}")
    summary[policy["name"]] = {k: all(r[k] for r in rows) for k in
                               ("at_arrival", "closed", "open_start", "open_end", "terminal",
                                "commanded_within_delta", "to_contact_within_delta")}
    summary[policy["name"]]["word"] = all(r["word_after"] == TARGET6 for r in rows)

print()
print("wins on every listed choice (all = yes):")
print(f"   {'policy':62} A   C   O0  O1  E   W   cmd hit")
for name, s in summary.items():
    print(f"   {name:62} {yn(s['at_arrival'])} {yn(s['closed'])} {yn(s['open_start'])} {yn(s['open_end'])} "
          f"{yn(s['terminal'])} {yn(s['word'])} {yn(s['commanded_within_delta'])} {yn(s['to_contact_within_delta'])}")

# expectations proved in audit/evidence/scratch/FrozenDeparture.lean
S = summary
assert not S["none (score at the arrival)"]["closed"]
assert not S["sweep 1/64 (dyadic, below delta)"]["closed"]
assert not S[POLICIES[3]["name"]]["closed"] and S[POLICIES[3]["name"]]["commanded_within_delta"]
assert S["sweep delta = (625/576 @ 4)"]["closed"] and S["sweep delta = (625/576 @ 4)"]["commanded_within_delta"]
assert not S["sweep delta = (625/576 @ 4)"]["open_start"] and not S["sweep delta = (625/576 @ 4)"]["open_end"]
assert not S["sweep delta = (625/576 @ 4)"]["terminal"]
for name in (POLICIES[5]["name"], "sweep 1/32 (dyadic)", "replay the issued piece once (9/4 @ 4)"):
    assert S[name]["closed"] and S[name]["open_end"] and S[name]["to_contact_within_delta"]
    assert not S[name]["terminal"] and not S[name]["commanded_within_delta"] and not S[name]["open_start"]
assert S["compose reversed arrival with peg"]["terminal"] and S["compose reversed arrival with peg"]["commanded_within_delta"]
assert S["undo the motion that ran, then replay the piece"]["terminal"]
assert not S["undo the motion that ran, then replay the piece"]["commanded_within_delta"]
assert S["8-pulse gap report -> dyadic advance (FEEDBACK)"]["word"]
assert not S["8-pulse gap report -> dyadic advance (FEEDBACK)"]["terminal"]

# ------------------------------------------------ part C: the two-run witness
print()
print("== C. Smallest witness: the coarse and inserted runs ==")
a0, a1 = execute_motion(piece, FAMILY[0][1]), execute_motion(piece, FAMILY[-1][1])
g0, g1 = peg.minus(a0), peg.minus(a1)
print(f"required terminal displacement: coarse {show(g0)}, inserted {show(g1)}")
assert g0.power == 1 and cmp_len(g1, DELTA) == 0
grid = [dyadic(m, 10) for m in range(0, 1 << 10)]
both = [c for c in grid if same_point(add_lengths(a0, c), peg) and same_point(add_lengths(a1, c), peg)]
either = [c for c in grid if same_point(add_lengths(a1, c), peg)]
print(f"depth-10 dyadic displacements landing on the peg in both runs: {len(both)}; in the inserted run: {len(either)}")
ticks = [Q(k, 64) for k in range(65)]
for name, command in (("delta", DELTA), ("1/32", dyadic(1, 5))):
    on0 = [str(s) for s in ticks if same_point(add_lengths(a0, Reading(command.power ** s.numerator, command.scale * s.denominator)), peg)]
    on1 = [str(s) for s in ticks if same_point(add_lengths(a1, Reading(command.power ** s.numerator, command.scale * s.denominator)), peg)]
    print(f"sweep {name}: ticks k/64 at which the marker is on the peg: coarse {on0}, inserted {on1}")
w0, w1 = observe_gap(a0, peg, 8), observe_gap(execute_motion(piece, FAMILY[1][1]), peg, 8)
print(f"8-pulse gap reports: coarse {w0}, {{65/64, 3/2}} {w1} (equal words, different required displacements)")
assert w0 == w1 == "0" * 8

# --------------------------------------------- part D: cap delta against delta+epsilon
print()
print("== D. One dyadic forward command chosen before P, crossing verdict, stationary peg ==")
print("   h   largest m/2^h <= delta: crosses on every listed P?   least m/2^h > delta: crosses on every listed P?   excess over delta")
for h in range(5, 17):
    m = floor_delta(h)
    low, high = dyadic(m, h), dyadic(m + 1, h)
    assert cmp_len(low, DELTA) < 0 < cmp_len(high, DELTA)
    low_ok = all(cmp_len(peg.minus(execute_motion(piece, v)), low) <= 0 for _, v in FAMILY)
    high_ok = all(cmp_len(peg.minus(execute_motion(piece, v)), high) <= 0 for _, v in FAMILY)
    assert not low_ok and high_ok
    print(f"  {h:2}   {m}/2^{h}: {yn(low_ok)}                               {m + 1}/2^{h}: {yn(high_ok)}"
          f"                              ~{approx(high) - approx(DELTA):.3e} < 2^-{h}")

# -------------------------------------------------- part E: travel controls
print()
print("== E. Same endpoint, different travel ==")
a, b = Q(1, 8), Q(1, 12)
signed = [a, -b]
forward = [a] + [b] * 11
for name, prog in (("1/8 forward, 1/12 backward", signed), ("1/8 forward, eleven 1/12 forward", forward)):
    print(f"  {name:34} commands={len(prog):2} lifted net={sum(prog)} endpoint mod 1={sum(prog) % 1} "
          f"travel={sum(abs(x) for x in prog)}")
assert sum(signed) % 1 == sum(forward) % 1 == Q(1, 24)
assert (sum(map(abs, signed)), sum(map(abs, forward))) == (Q(5, 24), Q(25, 24))
print("  on the 01 play, from the actual arrival of each run:")
for label, vertices in FAMILY:
    arrival = execute_motion(piece, vertices)
    gap = peg.minus(arrival)
    motion = arrival.minus(piece.length)
    undo = add_lengths(motion, piece.length)
    forward_only = add_lengths(ONE.minus(motion), piece.length)
    replay_overrun = piece.length.minus(gap)
    print(f"   {label:24} compose: travel~{approx(gap):.6f} | undo+replay: travel~{approx(undo):.6f} | "
          f"forward replacement of the undo: travel~{approx(forward_only):.6f} | "
          f"one replay: contact after ~{approx(gap):.6f}, overrun ~{approx(replay_overrun):.6f}")
    assert same_point(add_lengths(arrival.minus(motion), piece.length), peg)
    assert cmp_len(undo, DELTA) > 0

# ------------------------------------------------- part F: six-pulse timing control
print()
print("== F. Six-pulse score before and after the correction (repository functions) ==")
plan = prepare(piece, 6)
late = feedback_run(plan, FAMILY[-1][1])
early = feedback_run(plan, FAMILY[-1][1], score_before=True)
print(f"  inserted run, report {late.report}: scored before {early.scored.word}, after {late.scored.word}, target {plan.target_word}; "
      f"same final position: {same_point(early.position, late.position)}; exact contact after: {late.scored.contact}")
assert (early.scored.word, late.scored.word, plan.target_word) == ("100011", "100101", "100101")
for name, command in (("delta", DELTA), ("1/32", dyadic(1, 5))):
    for label, vertices in (FAMILY[0], FAMILY[-1]):
        arrival = execute_motion(piece, vertices)
        end = add_lengths(arrival, command)
        print(f"  sweep {name:5} on {label:20} six-pulse word at start {arrival.word(6)}, at end {end.word(6)}")

# --------------------------------------------- part G: seeded random refinements
print()
print("== G. Seeded random rational refinements (denominators up to 32) ==")
rng = random.Random(20261202)
count = 0
worst = ZERO
fails_low = 0
for _ in range(300):
    inner = {Q(rng.randrange(den + 1, 2 * den), den) for den in (rng.choice([3, 5, 6, 7, 8, 12, 16, 24, 32]),) * rng.randrange(1, 4)}
    vertices = partition(*inner)
    arrival = execute_motion(piece, vertices)
    gap = peg.minus(arrival)
    assert cmp_len(ZERO, gap) <= 0 and cmp_len(gap, DELTA) <= 0
    if cmp_len(gap, worst) > 0:
        worst = gap
    for command in (DELTA, dyadic(1, 5), piece.length, HIGH):
        _, _, contact = execute(arrival, [(+1, command)])
        assert contact is not None and cmp_len(contact[1], DELTA) <= 0
    for command in (dyadic(1, 5), piece.length, HIGH):
        assert not same_point(add_lengths(arrival, command), peg)
    composed = add_lengths(arrival, frac(gap))
    assert same_point(composed, peg)
    fails_low += cmp_len(gap, LOW) > 0
    count += 1
print(f"  {count} refinements: every gap lies in [0, delta]; largest seen ~{approx(worst):.6f} (delta ~{approx(DELTA):.6f})")
print(f"  sweeps delta, 1/32, {floor_delta(H) + 1}/2^{H} and one replay each crossed the peg on all {count}; "
      f"the three longer ones ended off the peg on all {count}")
print(f"  the capped dyadic {floor_delta(H)}/2^{H} failed to reach the peg on {fails_low} of {count}")
print("all assertions passed")
