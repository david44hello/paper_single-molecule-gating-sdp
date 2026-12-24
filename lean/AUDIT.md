# Kernel axiom audit

Lean reported dependencies for 50 distinct declarations in 50 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 6.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `GatingSDP.ReversibleCTMC.def_2_1` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.ReversibleCTMC.def_2_1_balance` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.ReversibleCTMC.sec_2_1_entry_exit` | 47 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.ReversibleCTMC.sec_2_1_stationary` | 45 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.ReversibleCTMC.sec_2_1_vectors` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.ReversibleCTMC.thm_2_4_4_pooled_pairs` | 49 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.ReversibleCTMC.thm_2_9_exists` | 51 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.cor_2_8_1_frames` | 50 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.corollary_2_8_1` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.corollary_2_8_2` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.mahal_eq_norm` | 48 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.process_exists` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.proposition_2_11_design` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.proposition_2_11_rate` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.remark_2_10` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.tests_level` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.theorem_2_2_1` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.theorem_2_2_2` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.theorem_2_2_3` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.theorem_2_2_3_check` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.theorem_2_2_density` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.theorem_2_3_1` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.theorem_2_3_2` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.theorem_2_3_3` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.theorem_2_3_3_chain` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.theorem_2_3_3_outer` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.theorem_2_3_4_duality` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.theorem_2_3_4_program` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.theorem_2_4_1` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.theorem_2_4_2` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.theorem_2_4_3` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.theorem_2_4_4_box` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.theorem_2_4_4_naive` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.theorem_2_4_4_observed` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.theorem_2_4_4_pooled` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.theorem_2_4_4_symm` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.theorem_2_4_density` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.theorem_2_5_1` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.theorem_2_5_1_cycle` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.theorem_2_5_1_frames` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.theorem_2_5_2` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.theorem_2_5_3` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.theorem_2_5_3_gateway` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.theorem_2_5_3_sweep` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.theorem_2_5_density` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.theorem_2_6` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.theorem_2_7` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.theorem_2_9_1` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.theorem_2_9_2` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.theorem_2_9_3` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
