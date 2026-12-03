#!/bin/sh
# Run the repository's documented Python and single-file Lean checks for the
# frozen-departure material, each through run_step.sh so that a log and a
# .meta record are kept per command.
#
# Usage: sh run_repo_checks.sh <checkout>
set -u
here=$(cd "$(dirname "$0")" && pwd)
checkout=$1
step() {
  label=$1
  dir=$2
  shift 2
  sh "$here/run_step.sh" "$label" "$dir" "$@"
  echo "$label exit=$?"
}
step 07a-refinement            "$checkout" python3 -B experiments/benford-extract/refinement.py
step 07b-test-refinement       "$checkout" python3 -B experiments/benford-extract/test_refinement.py -v
step 07c-refined-travel        "$checkout" python3 -B experiments/benford-extract/refined_travel.py
step 07d-pulse-feedback        "$checkout" python3 -B experiments/benford-extract/pulse_feedback.py
step 07e-pulse-feedback-h6k4   "$checkout" python3 -B experiments/benford-extract/pulse_feedback.py --horizon 6 --knots 4
step 07f-test-pulse-feedback   "$checkout" python3 -B experiments/benford-extract/test_pulse_feedback.py -v
step 07g-contact-interfaces    "$checkout" python3 -B experiments/benford-extract/contact_interfaces.py
step 07h-test-contact          "$checkout" python3 -B experiments/benford-extract/test_contact_interfaces.py -v
step 07i-issued-orbit          "$checkout" python3 -B experiments/counting-extract/issued_orbit.py
step 07j-test-counting         "$checkout" python3 -B experiments/counting-extract/test_counting.py -v
step 08a-midpoint-release      "$checkout/formal" lake env lean ../experiments/benford-extract/MidpointRelease.lean
step 08b-after-release         "$checkout/formal" lake env lean -DwarningAsError=true ../experiments/benford-extract/AfterRelease.lean
