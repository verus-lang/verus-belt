# VerusBelt

This contains the Rocq development validating the contributions of _VerusBelt: A Semantic Foundation for Verus's Proof-Oriented Extensions to the Rust Type System_.

VerusBelt has had substantial enhancements since the publication. For the artifact associated with the paper, see https://zenodo.org/records/19080059
or see the branch `artifact-2026-with-small-improvements` for the artifact with only minor enhancements.

# Documentation

See [https://verus-lang.github.io/verus-belt/] for language semantics and typing rules.

# Installation

First, install Rocq (formerly Coq) 8.20.0.

You need to have [opam](https://opam.ocaml.org/) >= 2.0 installed.

The simplest option is to create a fresh *local* opam switch with everything:

```
opam update
opam switch create -y . ocaml-base-compiler.4.14.2
opam pin coq 8.20.0
eval $(opam env)
```

then run:

```
make -j4
```

If you prefer to use your package manager to install Iris, rather than using the artifact's
local copy, then install Iris 4.3.0 and stdpp 1.11.0:

```
opam repo add rocq-released https://rocq-prover.github.io/opam/released/
opam repo add iris-dev https://gitlab.mpi-sws.org/iris/opam.git
opam pin coq-iris 4.3.0
```

and run:

```
make all_using_opam -j4
```
