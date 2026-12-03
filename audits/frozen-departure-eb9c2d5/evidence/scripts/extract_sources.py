#!/usr/bin/env python3
"""Copy the cited line ranges of the pinned source passages out of local git objects.

Usage: python3 -B extract_sources.py <landfall-checkout> <output-dir>

Read-only on every repository: it runs `git show <commit>:<path>` and writes the
numbered lines to <output-dir>. Sibling checkouts are the ones AGENTS.md names
(`../SlideRule`, `../wedoincircles`); a missing checkout or commit is reported,
not worked around.
"""
import subprocess
import sys
from pathlib import Path

checkout = Path(sys.argv[1]).resolve()
out = Path(sys.argv[2]).resolve()
out.mkdir(parents=True, exist_ok=True)

PASSAGES = [
    ("plan-042b9b6-two-readings.txt", checkout, "042b9b62d5af5fcdc65f3825f8f511c00e71c1b9",
     "LANDFALL-LEAN-PLAN.md", 171, 175),
    ("plan-042b9b6-handoff.txt", checkout, "042b9b62d5af5fcdc65f3825f8f511c00e71c1b9",
     "LANDFALL-LEAN-PLAN.md", 238, 242),
    ("sliderule-f484071-section5.txt", checkout.parent / "SlideRule", "f484071d8f1e3323ba36beec2e19222b0e84bef8",
     "landfall/LANDFALL.md", 132, 138),
    ("sliderule-f484071-observation.txt", checkout.parent / "SlideRule", "f484071d8f1e3323ba36beec2e19222b0e84bef8",
     "landfall/LANDFALL.md", 148, 154),
    ("wedoincircles-6a215d9-dido.txt", checkout.parent / "wedoincircles", "6a215d98692fc066fc6683216d93f06f3f2a497a",
     "iso/DIDOS-PREROGATIVE.md", 6, 21),
]

for name, repo, commit, path, first, last in PASSAGES:
    result = subprocess.run(["git", "-C", str(repo), "show", f"{commit}:{path}"],
                            capture_output=True, text=True)
    if result.returncode != 0:
        print(f"UNAVAILABLE {name}: {result.stderr.strip()[:200]}")
        continue
    lines = result.stdout.splitlines()
    body = [f"{i}: {lines[i - 1]}" for i in range(first, min(last, len(lines)) + 1)]
    header = f"# {repo.name} {commit} {path} lines {first}-{last}\n"
    (out / name).write_text(header + "\n".join(body) + "\n", encoding="utf-8")
    print(f"wrote {name}: {len(body)} lines")
