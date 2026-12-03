#!/bin/sh
# Usage: run_step.sh <label> <workdir> <command...>
# Runs one reproduction step, recording command, revision, working directory,
# start/end times, elapsed seconds and exit status alongside the raw log.
# Logs go to audit/evidence/logs/<label>.log and <label>.meta in the return directory.
set -u
HERE="$(cd "$(dirname "$0")" && pwd)"
LOGDIR="$HERE/../logs"
label="$1"; shift
workdir="$1"; shift
mkdir -p "$LOGDIR"
log="$LOGDIR/$label.log"
meta="$LOGDIR/$label.meta"
cd "$workdir" || exit 97
rev="$(git rev-parse HEAD 2>/dev/null)"
start_epoch="$(date +%s)"
{
  echo "label: $label"
  echo "command: $*"
  echo "workdir: $(pwd)"
  echo "revision: $rev"
  echo "git_status_short_lines: $(git status --short 2>/dev/null | wc -l | tr -d ' ')"
  echo "LEAN_NUM_THREADS: ${LEAN_NUM_THREADS-<unset>}"
  echo "ulimit_n_soft: $(ulimit -n)"
  echo "start_utc: $(date -u +%Y-%m-%dT%H:%M:%SZ)"
} > "$meta"
"$@" > "$log" 2>&1
status=$?
end_epoch="$(date +%s)"
{
  echo "end_utc: $(date -u +%Y-%m-%dT%H:%M:%SZ)"
  echo "elapsed_seconds: $((end_epoch - start_epoch))"
  echo "exit_status: $status"
  echo "log_lines: $(wc -l < "$log" | tr -d ' ')"
} >> "$meta"
exit $status
