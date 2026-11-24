#!/bin/sh
# The plans `Tamalean/Test/Search/TamarinRanking.lean` pins, each compared with Tamarin's proof of
# the same lemma (`compare.py`), in the order of the test file.  `comparison.txt` is its output:
#   sh scripts/tamarin-ranking/compare-all.sh > scripts/tamarin-ranking/comparison.txt
#
# With `--check` (CI runs `sh scripts/tamarin-ranking/compare-all.sh --check` after the tests), it
# fails where `tamarinSmart`'s plans leave Tamarin's proofs: a step where the two tools take
# different goals (`≠`) or the plan solves one of Tamarin's goals earlier (`↕`), each named by its
# lemma and its path, or an output that is not `comparison.txt` (shown as a diff).  It reads the
# pins only; `lake test` checks that they are the plans `certify` finds today.
#
# When it fails: a `≠` or a `↕` is a change to the ranking, so fix the ranking.  A diff alone (a
# step one tool has and the other does not, `+` or `-`, which comes from the two constraint
# systems, not the ranking) is accepted by regenerating `comparison.txt` with the command above
# and explaining the new alignment in the pull request.
cd "$(dirname "$0")" || exit 1
T=../../Tamalean/Test/Search/TamarinRanking.lean

# Every comparison, in order; with `--check`, each also checks its steps, and the status is 1
# where one of them fails.
compare_all() {
  status=0
  i=0
  for x in minimal_nonce_secrecy:nonce_secrecy \
           minimal_runningImpliesFreshLemma:runningImpliesFreshLemma \
           minimal_noninjective_agreement_A:noninjective_agreement_A \
           minimal_injective_agreement_A:injective_agreement_A \
           dh_ni_agreement_init:ni_agreement_init \
           dh_ni_agreement_resp:ni_agreement_resp \
           dh_forward_secrecy:forward_secrecy \
           LAK06_helpingSecrecy:helpingSecrecy; do
    echo "## ${x%%:*}"
    python3 -I compare.py $1 "proofs/${x%%:*}.txt" "${x#*:}" "$T" "$i" || status=1
    echo
    i=$((i + 1))
  done
  return "$status"
}

if [ "$1" != "--check" ]; then
  compare_all
  exit
fi
out=$(mktemp) || exit 1
trap 'rm -f "$out"' EXIT
status=0
compare_all --check > "$out" || status=1
if ! diff -u comparison.txt "$out"; then
  echo "scripts/tamarin-ranking/comparison.txt is not the comparison of the pinned plans (the" >&2
  echo "diff above): regenerate it with compare-all.sh and explain the new alignment in the PR." >&2
  status=1
fi
if [ "$status" -eq 0 ]; then echo "The plans pinned for tamarinSmart are in line with Tamarin's proofs."; fi
exit "$status"
