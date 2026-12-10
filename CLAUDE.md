# CLAUDE.md — LeanMPCTheorems

## The specification is binding

`MPC_Six_Theorems_Lean_Spec.md` (in this folder) is the **binding specification** of this project.

- Its **definitions and theorem statements are fixed**. Do not change, weaken, specialise or "simplify" them.
- It contains **no proofs**. Every proof in this repository is written here, in Lean, from the
  definitions and statements of the spec.
- Where the spec and this file disagree, the spec wins.

## Hard rules (summary of spec §12–§13)

1. **Statements are never weakened.** Each endpoint's Lean type states exactly the spec item:
   same quantifiers, same hypotheses, same conclusion. No extra hypotheses: no finiteness,
   compactness, continuity, sign or decidability assumptions unless the item lists them.
   Decidability instances are used only for concrete finite instances.
2. **No gaps.** The sources never contain `sorry`, `admit`, `axiom` declarations, `native_decide`,
   `implemented_by` or `unsafe`.
3. **Axioms.** Only `propext`, `Classical.choice` and `Quot.sound` may appear in `#print axioms`
   of any endpoint. `scripts/Audit.lean` imports the whole library and checks every endpoint of
   spec §11.
4. **Representation changes** (e.g. lists instead of tuples, `Finset` instead of `Set`,
   ℕ∞-profiles instead of ρ) are allowed only with a **proved equivalence lemma**, recorded in
   `docs/THEOREM_MAP.md`.
5. **Docstrings.** Every endpoint carries a docstring with its item number,
   e.g. `/-- Theorem 2.1 (committed inputs). -/`.
6. **Build after every change.** Work module by module; keep every module compiling (`lake build`,
   no errors, no `sorry` warnings) before starting the next.
7. **Record every endpoint** in `docs/THEOREM_MAP.md`: item ↔ Lean declaration ↔ file ↔ line, plus
   any equivalence lemmas used and any change of representation. Cite the spec revision used.
8. Definitions, endpoint statements and names follow spec §3–§11 (namespace `MPC`). Auxiliary
   definitions, lemmas and proofs are free. A different endpoint name is allowed only if it is
   recorded in `docs/THEOREM_MAP.md`.
9. **Controls** (spec §10) guard the definitions against vacuity; all must be proved in
   `Controls.lean`, each in its milestone. `decide` may be used where the definitions involved
   are computable (never `native_decide`).
10. `docs/VALIDATION.md` records Lean version, Mathlib revision, date, commands, audit output and
    number of declarations audited.
11. **Review** (spec §12.7, §13). Every milestone gets an independent review in
   `docs/REVIEW_<milestone>.md`, written by the Reviewer in a separate session. The Prover never
   writes review conclusions: it links the review file from `docs/THEOREM_MAP.md` ("Reviewer
   record") and records how each finding was resolved or accepted.

Roles (spec §13, revision 7): *Leader* (owns spec and milestone plan, merges a module only when
build, audit and its controls pass), *Prover* (definitions and proofs of the assigned module; this
agent), *Reviewer* (separate session, changes no file; compares every endpoint's Lean type with the
spec and writes `docs/REVIEW_<milestone>.md`).

## Milestones (spec §13, revision 7)

A milestone is merged only when the build, the audit and the controls assigned to it pass.

| # | Content | Modules | Controls | Status |
|---|---|---|---|---|
| M1 | D0, Lemma 0, explicit form of D0.2, D0.4–D0.8 | Basic/* | — | done (2026-12-09) |
| M2 | D1, Lemma 1.1; Theorem 2; Theorems 3.1–3.5 | Ladder/Rungs, Committed, Terminal/Reached | C3.1 | done (2026-12-09; reviewed in `docs/REVIEW_M1_M2.md`) |
| M3 | Theorem 4 | Robust/Policies, Robust/MinMax | C4.1, C4.2 | done (2026-12-09; reviewed in `docs/REVIEW_M3.md`) |
| M4 | Theorem 1.1; Theorems 1.4 and 1.5 except 1.4(iii) | Ladder/Profiles, Ladder/Onsets | C1.1–C1.4, C2.1 | done (2026-12-09; reviewed in `docs/REVIEW_M4.md`) |
| M5 | Theorems 1.2 and 1.3; Theorem 1.4(iii) | Ladder/Realisation (1.4(iii) too, as it uses 1.2) | — | done (2026-12-09; reviewed in `docs/REVIEW_M5.md`) |
| M6 | Theorem 3.6 | Terminal/Example1 | C3.2 | done (2026-12-09; reviewed in `docs/REVIEW_M6.md`) |
| M7 | Theorem 5 (5.1–5.3, 5.4a–c, 5.5(a)–(b)); presentations of D5.3 | Robust/Finite, Counter, DualRail, Nominal | C5.1–C5.3 | done (2026-12-09; reviewed in `docs/REVIEW_M7.md`) |
| M8 | Theorem 6 (6.0–6.3, 6.5), then ROT and 6.4 | Sampled/* | C6.1 | done (2026-12-09; reviewed in `docs/REVIEW_M8.md`) |
| M9 | Final check of all controls; audit, THEOREM_MAP, VALIDATION | Controls, scripts, docs | all | done (2026-12-10; reviewed in `docs/REVIEW_M9.md`) |

**Spec amendments** (recorded in `docs/THEOREM_MAP.md`, section "Spec amendments"). Revision 2 of
the spec added `Nonempty (X → U)` to Lemma 1.1(5) (converse) and to the D3 remark (A-1, A-2),
after M2 found both false when `X ≠ ∅ = U`. The counterexamples stay in the code as the reason.

Before proving any item, check it for degenerate cases (empty types, `N = 0`, empty sets). If an
item is false as stated, never weaken it silently: prove the weakest corrected version, prove a
counterexample to the original, and report both so that the Leader can amend the spec.

## Project facts

- This folder is the project root (the `LeanMPCTheorems/` directory of spec §2).
- Toolchain: Lean `v4.36.0` (`lean-toolchain`); Mathlib pinned to tag `v4.36.0` (`lakefile.toml`,
  `lake-manifest.json`). `autoImplicit` and `relaxedAutoImplicit` are disabled.
- Commands:
  - `lake exe cache get` — download Mathlib build artefacts (never compile Mathlib locally);
  - `lake build` — build the library (must finish with no errors and no `sorry` warnings);
  - `lake env lean scripts/Audit.lean` — axiom audit of the endpoints.
- `LeanMPCTheorems.lean` imports every module that exists. Do not add stub modules containing
  `sorry`; a module is created when its milestone is implemented.
- `lake env lean scripts/Audit.lean` also runs the coverage check: every identifier word inside a
  code span of `docs/THEOREM_MAP.md` must name an audited library declaration or be in
  `scripts/map_allowlist.txt` (add new notation or Mathlib names there; `MPC.` names must
  resolve). `python scripts/check_items.py` holds the full list of THEOREM_MAP rows that map spec
  items (endpoint tables and coverage tables): update it when a row is added or renamed.
- Every new endpoint goes into `scripts/Audit.lean` (`auditEndpoints`) and `docs/THEOREM_MAP.md`;
  update `docs/VALIDATION.md` after each milestone.

## Lean / Mathlib v4.36 notes

- Library files use the module system (as Mathlib does): first line `module`, then
  `public import …`, then `@[expose] public section` before `namespace MPC`. `@[expose]` keeps
  definitions unfoldable in later files (needed for `rw [Adm]`, `rfl`, `decide`). Scripts such as
  `scripts/Audit.lean` are plain (non-module) files.
- `add_le_add_left h a : b + a ≤ c + a` here (left/right swapped compared with older Mathlib).
  Prefer `add_le_add le_rfl h` or `gcongr`.
- Deprecated names (avoid them, the build must stay warning-free): `dif_pos`/`dif_neg` →
  `dite_eq_left`/`dite_eq_right`; `Set.mem_setOf_eq` → `Set.mem_ofPred_eq`;
  `Fin.coe_castAdd`/`coe_natAdd`/`coe_castSucc` → `Fin.val_castAdd`/`val_natAdd`/`val_castSucc`.
- For `Fin.snoc_castSucc`/`Fin.snoc_last` with non-dependent tuples, pass `(α := fun _ => U)`.
- D0 API to reuse: `prefixState` (ℕ-indexed), `finalState_eq_prefixState`, `adm_iff_pre`,
  `cost_eq_prefixCost`, the `*_append`/`*_snoc` lemmas (Lemma0.lean), `value_le_cost`,
  `le_value_iff`, `value_eq_top_iff`, `coe_add_value`, `ereal_coe_add_iInf`.
- M2 API to reuse (Ladder/Rungs.lean): `ereal_le_of_forall_pos_le_add`,
  `ereal_coe_add_le_coe_add_iff`, `exists_lt_of_biInf_lt`, `biInf_le_coe_iff`, `InfAttained`
  (+ `infAttained_iff`, `infAttained_of_finite`), `reach_antitone`, `finalState_mem_reach`,
  `value_zero_of_mem`/`_notMem`, `cost_cons`, `cons_mem_admSet_iff`, `pre_succ_iff`,
  `prefixCost_succ`, `rung_mono_right`, `rung_shift_iter`, `rung_one_iff_shiftProp`,
  `rung_zero_iff_wtc'`. P[S] API in Terminal/Reached.lean (`mem_admSet_withTerminal`, …).
- To split a plan `u : Fin (b + a) → U` as `Fin.append p q`:
  `obtain ⟨p, q, rfl⟩ : ∃ p q, u = Fin.append p q := ⟨_, _, Fin.append_castAdd_natAdd.symm⟩`.
  To get `b = c + 1` from `[NeZero b]`: `obtain ⟨c, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne b)`.
- Mathlib already provides `NeZero (b + a)` from `NeZero b`.
- Names: spec §11 endpoints without a `Problem.` prefix live directly in namespace `MPC`
  (e.g. `MPC.rung_shift`, taking `P` explicitly); definitions on a problem live in
  `MPC.Problem` (dot notation `P.Rung a b`).
- Unused hypotheses that the spec states must stay in the statement: write them as anonymous
  arrows (`1 ≤ N → …`) or with `_`-prefixed names, so that the unused-variables linter stays
  silent.
- `Σ` is a reserved token (Sigma types): never use it inside identifiers (`hΣ` breaks parsing);
  `Σ_N` of D4 is `SigmaCond`.
- EReal subtraction/negation (`EReal.sub_le_sub`, `EReal.add_ne_bot_iff`, …) needs
  `Mathlib.Data.EReal.Operations`. `gcongr` does not handle `EReal` subtraction; use
  `ereal_sub_add_le_sub_add`. `((5 : ℝ) : EReal) = 5` holds by `rfl`.
- M3 API (Robust/Policies.lean, Robust/MinMax.lean): `Policy.J_leaf`/`J_node`/`firstInput_node`
  (rfl), `Policy.firstInput_mem`, `Policy.bot_lt_J`, `Policy.J_nonneg`, `Policy.J_eq_zero`,
  `value_le_J`, `le_value_iff`, `value_zero_of_mem`/`_notMem`, `value_eq_top_of_notMem`,
  `exists_family_lt` (choice over all disturbances), `ereal_le_of_forall_real_gt`,
  `ereal_le_coe_add_of_forall_gt`, `ereal_coe_sub_add`, `Policy.J_sub_add_lt_top`, `value_det`,
  `Rr_det`. Note: a robust value can be `⊤` even when policies exist (unbounded worst case).
- `deriving Fintype` has no handler here: write `instance : Fintype T := ⟨{a, b}, fun x => by cases x <;> simp⟩`.
  `haveI` for a Prop-free instance triggers a linter: use `have`. Unused section instances need
  `omit [inst] in`.
- M4 API (Ladder/Profiles.lean, Ladder/Onsets.lean): `Problem.profile_le_iff`/`_eq_top_iff`,
  `profileOf_le_iff`, `profile_eq_profileOf_trueRungs`, `profileOf_principalUpSet`; `onsetS_le`,
  `le_onsetS`, `onsetT_le`, `le_onsetT`, `onsetS_eq_of`, `onsetS_eq_top_of`, `onsetT_eq_of`,
  `onsetT_eq_top_of`, `onsets_of_trueRungs_eq_principal`, `trueRungs_eq_principal_of`;
  `Problem.rung_iff_of_isFeasibilityOnly`, `Digraph.rung_iff` (`Λ(a,b) ⇔ R_b ∩ X_a ⊆ X_{a+1}`).
  Finite digraphs by `decide`: `Digraph.stepF`/`stepR`/`iterF`/`iterR`, `feasible_eq_iterF`,
  `reach_eq_iterR`, `rung_iff_finset`, `rung_iff_le_add` (rungs from a finite check once the
  `Finset`s are stationary). With an `abbrev problem := Digraph.problem …`, prove `Finset`
  identities as `show Digraph.iterF E F₀ n = {…} by decide` and then `rw`.
- M5 API (Ladder/Realisation.lean): `realisation`, `exists_digraph_rung_iff` (any admissible `β`
  is a digraph profile), `trueRungs_eq_ofProfile_of`, `Digraph.union_rung_iff` (disjoint unions on
  `ι × W`), `Digraph.mem_feasible_of_loop`/`mem_reach_of_loop`. "Some finite digraph problem" is
  `∃ (V : Type) (_ : Fintype V) (E : V → V → Prop) (T : Set V), …`. `Finset.single_le_sum` needs
  `Mathlib.Algebra.Order.BigOperators.Group.Finset`; `ENat.toNat_coe` → `ENat.toNat_natCast`.
- M6 API (Terminal/Example1.lean): simp lemmas `Example1.mem_Z`, `f_eq`, `ℓ_eq`, `Vf_eq`, `Xf_eq`
  for `problem.withTerminal S`; `Problem.mem_feasible_succ_iff` (Onsets) for `X_{N+1}`. Plans read
  off a sequence `s : ℕ → ℝ` (`fun i => s i`) make `Fin.tail` definitional (`adm_succ_of`). When a
  lemma's implicit plan must come from the goal, pass proofs as `by exact …` so they are elaborated
  after unification. Real square roots: `Real.sq_le`, `Real.sq_lt`, `Real.le_sqrt`,
  `Real.sqrt_le_iff`, `Real.sqrt_lt_sqrt`; limits: `tendsto_atTop_ciSup`, `lt_ciSup_iff`.
- Inserting an import line in Controls.lean shifts all its THEOREM_MAP line numbers.
- `if_pos`/`if_neg` are deprecated: use `ite_eq_left`/`ite_eq_right`; `dif_pos`/`dif_neg` →
  `dite_eq_left`/`dite_eq_right`. `omega` treats products of variables and `2 ^ k` as atoms (add
  expansions such as `k * (k + 2) = k * k + 2 * k` by `ring`). `cases h : f x` rewrites the goal
  too; to rewrite a whole hypothesis-proposition inside a goal use `eq_true h`/`eq_false h`.
- M7 API (Robust/Finite.lean): `FinRobust.mem_cpre`, `feas_succ`, `rsf_of_subset`,
  `feas_subset_succ_of_rsf`, `feas_stable`, `onset_le`, `le_onset`,
  `exists_iterate_eq_iterate_succ` (pigeonhole on iterates).
- M8 notes: for `x : ℝ≥0` use `NNReal.coe_nonneg x`, not `x.2` (`x.2` gives the `Subtype.val`
  coercion, which `linarith`/`rw` treat as a different term). `∫ τ, f τ + ∫ τ, g τ` parses as a
  single integral: write `(∫ τ, f τ) + ∫ τ, g τ`. `mul_le_mul_right'` is gone: use
  `mul_le_mul_of_nonneg_right`. Import `Mathlib.Basic.NNReal.Basic` (not `Mathlib.Data.NNReal.Basic`).
- Dependent sequences (`π : ∀ k, Policy N (x k)`) are built as `ℕ → Σ y, Policy N y` via
  `Nat.rec`; "start at `(x₀, π₀)`" is `⟨x 0, π 0⟩ = ⟨x₀, π₀⟩` in the Sigma type.

## Conventions used in the code (spec §1)

- Optimal values are `EReal` with `⨅` (empty infimum = `⊤`); costs of plans are `ℝ`.
- Plans of length `N` are `Fin N → U`; input `0` is applied first.
- "N ≥ 1" is written either as an instance `[NeZero N]` (when only `u 0` is needed, e.g. `S_N`)
  or as a horizon `M + 1` (when `Fin.tail`/`Fin.snoc` are needed, e.g. D0.8) — convention C1.
  Where `N ≥ 1` is only a hypothesis (not needed for typing) it is written `1 ≤ N`. In D2,
  `b ≥ 1` is `[NeZero b]` and horizons are written `b + a`.
- "∀ i < N, … u_i …" is written `∀ i : Fin N, …`; "Σ_{i<N}" is `∑ i : Fin N`.
- Tolerances enter as explicit hypotheses `0 < δ` and as "≤ … + δ".
