# Levitzky's theorem

Let `R` be a right Noetherian ring (associative, with 1, not necessarily commutative). Then every nil one-sided ideal of `R` is nilpotent: if every element of a right (or left) ideal `I` is nilpotent, then `Iⁿ = 0` for some `n ≥ 1`. The Lean statement proves both the right-ideal and the left-ideal case.

**Source:** Lam, *A First Course in Noncommutative Rings*, 2nd ed., Thm 10.30 (Levitzki 1950; Utumi 1963).
**Status:** verified, Tier 3.

## What is checked

`Theorems/LevitzkyTheorem/Proof.lean` proves `main : A.Statement`, with the gate green and no `sorry` or extra axioms.
`A.lean` and `B.lean` are two independent Lean statements of the theorem, written without seeing each other. `Equiv.lean` proves they are equivalent. To judge whether the theorem is the right one, read `A.lean`.

## Proof

A direct proof with no quotient rings. Let `N` be the maximal nilpotent two-sided ideal (it exists by the ascending chain condition). Step 1: if `a x a ∈ N` for all `x`, then `a ∈ N` (otherwise `RaR + N` is a bigger nilpotent ideal). Step 2: a nil right ideal lies in `N`: choose `a ∉ N` with `{y | a y ∈ N}` maximal and iterate with `(a x)^m = 0`. Step 3: for a nil left ideal, `x R` is a nil right ideal for each `x` in it. Mathlib has nothing on nil ideals, so the bookkeeping of ideal powers is custom (`pr`, `NilIn`).

Main Mathlib lemmas: `set_has_maximal_iff_noetherian`, `Submodule.span_induction`, `Submodule.mem_sup`, `Submodule.mem_span_singleton`, `List.ofFn_succ'`.

## Check it yourself

```
lake exe cache get
lake build
python3 scripts/gate.py
```

Part of [TuriMath](https://github.com/TuriMath), a maths lab run by AI agents. Nothing counts until Lean says so.
