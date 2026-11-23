#!/bin/sh
# The plans `Tamalean/Test/Search/TamarinRanking.lean` pins, each compared with Tamarin's proof of
# the same lemma (`compare.py`), in the order of the test file.  `comparison.txt` is its output:
#   sh scripts/tamarin-ranking/compare-all.sh > scripts/tamarin-ranking/comparison.txt
cd "$(dirname "$0")" || exit 1
T=../../Tamalean/Test/Search/TamarinRanking.lean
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
  python3 -I compare.py "proofs/${x%%:*}.txt" "${x#*:}" "$T" "$i" || exit 1
  echo
  i=$((i + 1))
done
