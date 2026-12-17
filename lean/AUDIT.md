# Kernel axiom audit

Lean reported dependencies for 40 distinct declarations in 40 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 13.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `GatingSDP.ReversibleCTMC.def_2_1` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.ReversibleCTMC.prop_2_11_flux_limit` | 51 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.ReversibleCTMC.thm_2_2_1_closed` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.ReversibleCTMC.thm_2_2_1_open` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.ReversibleCTMC.thm_2_2_2` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.ReversibleCTMC.thm_2_2_3_bins` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.ReversibleCTMC.thm_2_2_3_farkas` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.ReversibleCTMC.thm_2_2_3_poly` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.ReversibleCTMC.thm_2_3_1` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.ReversibleCTMC.thm_2_3_1_irreducible` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.ReversibleCTMC.thm_2_3_2` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.ReversibleCTMC.thm_2_3_3_chain` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.ReversibleCTMC.thm_2_4_1` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.ReversibleCTMC.thm_2_4_1_gram_laplace` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.ReversibleCTMC.thm_2_4_1_mean_laplace` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.ReversibleCTMC.thm_2_4_2_joint` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.ReversibleCTMC.thm_2_4_2_masked` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.ReversibleCTMC.thm_2_4_2_masked_laplace` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.ReversibleCTMC.thm_2_4_3` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.ReversibleCTMC.thm_2_4_4` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.ReversibleCTMC.thm_2_5_1_cycle` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.ReversibleCTMC.thm_2_5_1_oneway` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.ReversibleCTMC.thm_2_5_1_rank` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.ReversibleCTMC.thm_2_5_1_symm` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.ReversibleCTMC.thm_2_5_2` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.ReversibleCTMC.thm_2_5_3_certificate` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.ReversibleCTMC.thm_2_6_1` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.ReversibleCTMC.thm_2_6_2` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.ReversibleCTMC.thm_2_9_1` | 45 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.ReversibleCTMC.thm_2_9_2` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.ReversibleCTMC.thm_2_9_2_mean` | 47 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.ReversibleCTMC.thm_2_9_3` | 48 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.cor_2_8_1` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.cor_2_8_2` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.thm_2_3_3_necessity` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.thm_2_3_3_outer_example` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.thm_2_3_4_sound` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.thm_2_5_3_compress` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.thm_2_7` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `GatingSDP.thm_2_9_3_raise` | 49 | `Classical.choice`, `Quot.sound`, `propext` |
