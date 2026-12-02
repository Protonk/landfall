from fractions import Fraction

depth = 8
size = 2**depth
half = size // 2

def pulse(cell, peg, index):
    word = format((cell + peg) % size, "08b")
    return int(word[index])

def recover(read, total):
    folded = [Fraction(total)]
    for level in range(1, depth + 1):
        n = len(folded)
        windows = [read(n - j, depth - level) for j in range(n)]
        windows.append(total - windows[0])
        diffs = [windows[j] - windows[j + 1] for j in range(n)]
        lower = [(s + d) / 2 for s, d in zip(folded, diffs)]
        upper = [(s - d) / 2 for s, d in zip(folded, diffs)]
        folded = lower + upper
    return folded

settings = {(depth - level, p) for level in range(1, depth + 1)
            for p in range(1, 2 ** (level - 1) + 1)}
assert len(settings) == 255 and len({p for _, p in settings}) == 128
for cell in range(size):
    actual = recover(lambda p, i: pulse(cell, p, i), 1)
    assert actual == [int(k == cell) for k in range(size)]

for j in range(half):
    first = (j, (j - 1 + half) % size)
    second = ((j - 1) % size, j + half)
    distinguished = {(i, p) for i in range(depth) for p in range(size)
                     if sum(pulse(k, p, i) for k in first) !=
                     sum(pulse(k, p, i) for k in second)}
    assert distinguished == {(0, (half - j) % size), (0, -j % size)}
print("Reconstructed 256 point masses and checked 128 indispensable antipodal peg pairs.")
