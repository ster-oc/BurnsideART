# ART

A Lean 4 formalization of the infinitude theorem in Agatha Atkarskaya, Eliyahu
Rips and Katrin Tent, [*The Burnside problem for odd exponents*](https://arxiv.org/abs/2303.15997).

The free Burnside group on at least two generators is infinite for every odd
exponent at least 557. The formalization uses Mathlib's `FreeGroup` and
`PresentedGroup`, with all nth powers specified explicitly as relators:

```lean
theorem ART.freeBurnside_infinite (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 557 ≤ n) :
    Infinite (PresentedGroup (Set.range fun w : FreeGroup (Fin m) => w ^ n))
```

This is joint formalization work by [Elias Judin](https://github.com/eliasjudin) and
[Stefano Rocca](https://github.com/ster-oc), developed with OpenAI Codex.
The mathematical theorem is due to Atkarskaya, Rips and Tent. Sources,
contributions and AI assistance are recorded in `formalization.yaml`.

## Build

The project pins **Lean 4.36.0** and the stable **Mathlib 4.36.0** release.
`lake-manifest.json` records immutable revisions for every dependency.
From this directory, run:

```sh
lake exe cache get
lake build
```

The public entry point is:

```lean
import ART

#check ART.freeBurnside_infinite
```

The proof modules are under `ART/`; the final argument is in
[`ART/Infinitude.lean`](ART/Infinitude.lean).

## Comparator

`Challenge.lean` states only the group infinitude theorem using Mathlib
definitions. Its one intentional proof placeholder belongs to the independent
specification. `Solution.lean` proves the same statement as
`ART.Results.freeBurnside_infinite` using the formalization.

To compile the solution wrapper:

```sh
lake build Solution
```

To run the sandboxed comparison, use a non-root Linux account with `bubblewrap`
installed and run:

```sh
lake comparator --config comparator.json
```

The configuration permits only `propext`, `Classical.choice` and `Quot.sound`,
and requests both Lean's checker and the bundled NanoDa checker.

The library and Solution compile with the pinned toolchain, and the main proof
uses only the three permitted axioms. A successful sandboxed Comparator run
has not yet been recorded for this snapshot.

## License

The Lean formalization is released under the [Apache 2.0 license](LICENSE).
The source paper is a separate work and is linked above.
