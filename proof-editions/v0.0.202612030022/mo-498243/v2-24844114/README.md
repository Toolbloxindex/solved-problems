# Every Tannakian category embeds in a hereditary Tannakian category

[Paper PDF](proof.pdf) · [LaTeX source and bibliography](paper-source.zip) · [Lean evidence](https://github.com/Toolbloxindex/solved-problems/tree/v0.0.202612030024/results/mo-498243) · [Zenodo](https://doi.org/10.5281/zenodo.24844114)

Every Tannakian category over a field admits a fully faithful exact tensor embedding into a hereditary Tannakian category over the same field, with essential image closed under subobjects and quotients. A category of transitions built from a fibre functor over a field extension gives a Lean-verified answer to David Corwin’s question in both the neutral and non-neutral cases.

Full existence result, including the non-neutral case. Lean verified. Machine reviewed.

The result concerns existence of an embedding over the original field. The checked definition permits a fibre functor after a field extension. The public record does not document external expert review of the descent construction, full faithfulness or higher Ext vanishing.

OpenAI Codex generated the Lean proof with GPT-6.2 Sol, adapting the earlier transition-category construction, and assisted the readable proof and its review. Codex prepared and checked the exposition in this edition. The author takes responsibility for the content as published.
