# Models, configuration and research budgets

The public snapshot records proof artifacts and lineage; it is not a complete per-run environment log. The configuration below is the configuration observed in the active `erdos-307-f269124552b3-20261226-7` run at extraction time. Earlier runs may have used different model, advisor or restore settings.

| Setting | Observed value |
|---|---|
| Primary provider/model | OpenGateway `deepseek/deepseek-v4.1-flash-eco` |
| Primary reasoning settings | thinking enabled, reasoning effort `low` in the latest run |
| Strategic advisor | OpenAI Responses API, model `gpt-6-luna` |
| Advisor mode | `all` (strategic review, proof failures and declined early stops) |
| Advisor per-call output cap | `4096` tokens |
| Advisor per-turn call cap | `100` |
| Symbolic discovery | `SIMP_MATH_PROLOG=discover` |
| Lean execution | local `lake env lean` with Lean `4.37.0-rc1`, Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` |
| Lean concurrency (latest restore) | `LEAN_MAX_CONCURRENCY=4` |
| Seed restore batch cap (latest restore) | `100` goals per restore call |
| Turn limits | local unrestricted turns; no application model/subagent deadline |
| Proof autosave | enabled |
| Target review | enabled locally; frozen target remains approved and unresolved |

Advisor calls and Prolog discovery jobs are advisory. Only exact Lean compilation with statement checking and axiom auditing grants proof credit.
