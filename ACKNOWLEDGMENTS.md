# Acknowledgments

We gratefully acknowledge **Bhavik Mehta** for his [formalization of elementary topos theory in Lean 3](https://github.com/b-mehta/topos/tree/c9032b11789e36038bc841a1e2b486972421b983). Earlier versions of our work used adaptations of his proofs. His formalization influenced the questions we asked, the results we needed and our approach to formalizing them.

The [ElementaryToposes](ElementaryToposes) proofs were written in a separate Lean 4 project from mathematical specifications, textbook references and the pinned mathlib interfaces. The implementation agent received neither the earlier proofs and ports nor our application code. We then integrated these proofs with existing applications. The people and tools coordinating the wider project had prior exposure to Mehta’s work. The separation describes the inputs supplied for that implementation phase. We make no claim of complete independence or of review or endorsement by Mehta.

[ToposPort](ToposPort) includes Lean 4 adaptations of Mehta’s [power-object development](https://github.com/b-mehta/topos/blob/c9032b11789e36038bc841a1e2b486972421b983/src/power.lean#L1-L5), whose header specifies Apache 2.0. The [file-specific notices](THIRD_PARTY_NOTICES.md) identify them.

Mehta also wrote mathlib’s [Exponential ideals](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/CategoryTheory/Monoidal/Closed/Ideal.lean). The closed complement construction uses his results `Limits.PreservesFiniteProducts.of_exponentialIdeal` and `cartesianClosedOfReflective`.
