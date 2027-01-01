# On the Frattini subgroup of locally free groups

[Hexagon publication](https://hexagonmath.org/2612.09704) · [Paper](paper.pdf) · [Lean statement](FrattiniChallenge.lean) · [Lean proof](Frattini)

This repository proves in Lean 4 that every non-abelian locally free group has trivial Frattini subgroup. After this proof was completed, we learned of an earlier [preprint by Adam Henriksson](https://doi.org/10.5281/zenodo.24878978), posted on 5 December 2026, that proves the same theorem.

**The question it answers** ([Kourovka Notebook](https://arxiv.org/abs/1401.0300), 17.115, J. Wiegold): "Can a locally free non-abelian group have non-trivial Frattini subgroup?" No.

## Details

- **Terms:** a group is locally free if all its finitely generated subgroups are free. The Frattini subgroup is the intersection of all maximal subgroups, or the whole group if there are none.
- **In Lean:** the full theorem, for groups of every cardinality, with only mathlib as a dependency.
- **Henriksson's preprint:** as far as we know, it has the first proof of the full theorem. It describes itself as an AI-generated draft that needs further verification and independent review. We have not formalized its proof.
- **How the proofs compare:** the one here is different for countable groups. For uncountable groups it finds free letters in another and longer way, by ping-pong with matrices of size two, but then uses them in essentially the same way.
- **Known before:** S. Poss treated special cases in 1975, with a reduction that is also used here. For countable groups the theorem follows from a result of T. Gelander and Y. Glasner together with Mal'cev's local theorem. The paper has the references.
- **Written by:** Claude Opus 5.6 wrote the Lean proof and the paper. GPT-6.3 Astra wrote the Lean statement. Not peer reviewed.

## Checking the Lean proof

[`FrattiniChallenge.lean`](FrattiniChallenge.lean) holds only the definition and the statements, so that is the file to read. To build the proof:

    lake exe cache get
    lake build

To check that the proof matches the challenge file and uses only the standard axioms (needs `bubblewrap`):

    lake comparator --config comparator.json

We may have missed earlier work. If you know of any, or spot an error, please open an issue. The paper and the Lean code are released under the [Apache 2.0 licence](LICENSE).
