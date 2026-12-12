# Scott Models and the Complexity of the Omega Rule

[![Lean CI](https://github.com/Galuisss/scott-models-and-the-complexity-of-the-omega-rule/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/Galuisss/scott-models-and-the-complexity-of-the-omega-rule/actions/workflows/lean.yml)

Lean 4 formalization of *Scott Models and the Complexity of the Omega Rule* by Xuyang Peng.

[Joint.single_function](Joint.lean) gives one closed βη-normal abstraction Ψ. On Scott numerals, the set of n for which 𝓗ω proves Ψ cₙ = Ψ c₀ is Π¹₁-complete under primitive recursive injections. All the instances have the same value in every Scott model.

## Build

The toolchain pins Lean 4.36.0. [lakefile.toml](lakefile.toml) and [lake-manifest.json](lake-manifest.json) pin Mathlib and its dependencies. With [elan](https://github.com/leanprover/elan) installed, run these commands in the repository root.

```sh
lake build --wfail
lake env lean -DwarningAsError=true Audit.lean
```

[Audit.lean](Audit.lean) displays the definitions, principal statements and axiom dependencies.

## Theorems

| Entry point | Result |
| --- | --- |
| [Scott](Scott.lean) | `Scott.incomplete` gives two closed terms which are βη-inequivalent and agree in every reflexive pointed dcpo. `Scott.Witness.minimum` and `Scott.Witness.absorbs` give a least closed-term value absorbing every closed argument. |
| [Full](Scott/Full.lean), [ScottExtras](Joint/ScottExtras.lean) | `Scott.Full.equation` treats continuous application and representation of all continuous self-maps. The core of common idempotent lower bounds is algebraic with finite principal ideals at compact elements. |
| [Main](HOmega/Main.lean) | `HOmega.complete_closed` and `HOmega.complete_open` establish Π¹₁-completeness of the two word problems. `HOmega.setPi11_iff` relates the set-quantifier and tree definitions. |
| [Flow](Joint/Flow.lean) | `Joint.ref_complete` and `Joint.ref_strong` establish completeness of a fixed class among closed terms. |
| [Joint](Joint.lean) | `Joint.Slice` gathers the common observations and separations of one function. `Joint.prescribed` realizes any Π¹₁ set P by making 0 and all successors of members of P one 𝓗ω-class. Every remaining index forms a singleton. |

## Reading the joint proof

* [Kernel](Joint/Kernel.lean) and [FlowPsi](Joint/FlowPsi.lean) build the tree program and its reference branch. Each Ψ cₙ has a unique βη-redex at its root, as proved in [KernelPsi](Joint/KernelPsi.lean).
* [FlowProjection](Joint/FlowProjection.lean) uses finite tests along infinite paths to read back well-foundedness. [FlowContext](Joint/FlowContext.lean) transfers β-normal results in arbitrary contexts. The instances have the same Böhm tree.
* [Heta](Joint/Heta.lean) separates distinct indices in the least sensible extensional theory 𝓗η. [Reflection](Joint/Reflection.lean) gives the β and βη separations in the syntax used for Scott models.
* [Bridge](Joint/Bridge.lean) interprets the same programs in Scott models. [ClockSem](Joint/ClockSem.lean) approximates the recursion guard. [Sem](Joint/Sem.lean) and [SemFamily](Joint/SemFamily.lean) prove equality of denotations for all instances, including the formulation by representability.

## Kernel checks

The first command replays the imports in a fresh Lean environment. The remaining Bash commands check all safe project declarations and their transitive dependencies with the Lean kernel and Nanoda.

```bash
lake env leanchecker --fresh Joint
lake env lean -DwarningAsError=true ExportRoots.lean > .lake/roots
mapfile -t roots < .lake/roots
lake env leanexport Joint -- "${roots[@]}" > .lake/proofs.ndjson
lake env leanchecker --from-export .lake/proofs.ndjson
lake env nanoda_bin nanoda.json < .lake/proofs.ndjson
```

The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.
