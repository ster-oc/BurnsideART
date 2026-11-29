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

To reproduce the paranoid check, start from a fresh checkout with no `.lake`
directory and run the following as a non-root Linux user with `bubblewrap` installed.

```sh
lake comparator --paranoid --config comparator.json
```

On 28 November 2026, the sandboxed check passed at
[commit `4b46cc1`](https://github.com/ster-oc/BurnsideART/commit/4b46cc1e97dfad15f906c1c1044987bfd13419aa).
With Lean 4.36.0, Comparator matched `ART.Results.freeBurnside_infinite` to
the challenge and checked its proof against the three permitted axioms
(`propext`, `Classical.choice` and `Quot.sound`). Every kernel accepted the
solution. The command exited 0 after 12 min 17.74 s.
[Full run log](verification/comparator-4b46cc1.log)

## License

The Lean formalization is released under the [Apache 2.0 license](LICENSE).
The source paper is a separate work and is linked above.
