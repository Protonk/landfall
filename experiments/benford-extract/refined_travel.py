"""Three right motions after one issue. Compare frozen and halfway departures."""

from fractions import Fraction as Q

from rational_fit import Cursor, MidpointFit, Reading
from refinement import add_lengths, correct_midpoint, issue_01


def finish_travel(motion, departure, parent, peg):
    # Run the installed cell increments directly on the placed cursor.
    arrival = motion.move(departure, parent - departure.x).reading
    right = arrival.minus(departure.reading)
    # The receiver gets the actual arrival and peg. It never inspects the partition.
    side = arrival.minus(peg).word(1)
    adjustment = peg.minus(arrival)
    finish = add_lengths(arrival, adjustment)
    assert finish.minus(peg).power == 1
    return right, side, adjustment


def main():
    issue = issue_01()
    parent = issue.partition[1]
    start_x = issue.knots.last.x
    split = correct_midpoint(issue.piece, parent / issue.knots.first.x)
    pair = add_lengths(issue.piece.length, split.total)
    frozen = Cursor(start_x, issue.piece.length)
    halfway = Cursor(start_x, Reading(pair.power, 2 * pair.scale))
    half_gap = Reading(split.correction.power, 2 * split.correction.scale)
    peg = Reading(parent / issue.knots.first.x, 1)
    assert halfway.reading.word(3) == issue.piece.promised_word() == "010"

    partial = tuple(sorted((*issue.partition, Q(9, 8))))
    inserted = tuple(sorted((*partial, start_x)))
    motions = [
        (issue.partition, Reading(Q(3, 2), 2)),
        (partial, Reading(Q(16, 9), 3)),
        (inserted, Reading(Q(6, 5), 1)),
    ]
    print(f"issued {frozen.reading.power} at scale 4, halfway {halfway.reading.power} at scale 8")
    observations = []
    for partition, expected_right in motions:
        motion = MidpointFit(partition)
        old_right, _, forward = finish_travel(motion, frozen, parent, peg)
        assert old_right.minus(expected_right).power == 1
        assert forward.power >= 1 and forward.minus(split.correction).power <= 1
        right, side, adjustment = finish_travel(motion, halfway, parent, peg)
        assert right.minus(expected_right).power == 1
        assert adjustment.minus(half_gap).power <= 1 <= add_lengths(adjustment, half_gap).power
        observations.append((side, adjustment))
        print(f"  right {expected_right.power} at scale {expected_right.scale}")
        print(f"    frozen: forward {forward.power} at scale {forward.scale}, contact")
        print(f"    halfway: pulse {side}, adjust by {adjustment.power} "
              f"at scale {adjustment.scale}, contact")

    distinct = [adj for _, adj in observations]
    assert all(a.minus(b).power != 1 for i, a in enumerate(distinct) for b in distinct[i+1:])
    assert len({bit for bit, _ in observations}) == 2
    assert issue.piece.length.word(4) == "0100"


if __name__ == "__main__":
    main()
