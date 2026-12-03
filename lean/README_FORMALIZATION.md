# Lean formalization

This folder contains a Lean 4 formalization of every numbered statement of the paper and of both algorithms, together with a script that recompiles the development from scratch and checks the axioms on which each public theorem depends. A reader who doubts a construction, a probability estimate or a running-time bound can consult a proof checked by the Lean kernel. The value of that check depends on how faithfully the formal statements express the printed ones and on what they assume. This file therefore maps the statements of the paper to declarations, states the classical hypotheses and the modelling conventions, identifies the proofs that follow another route and the claims left outside, and explains how to repeat the check.

The folder holds the 1372 modules of `MostLikelyDelaunay/`, the root file `MostLikelyDelaunay.lean`, which reaches all of them through its imports, the Lake configuration (`lakefile.toml`, `lake-manifest.json` and `lean-toolchain`), and the folder `verification/`. There, `check.py` is the checker and `Axioms.lean` contains one `#print axioms` command for each of the 5929 public theorems of the development.

## Names and layout

Each source header names a scientific topic in the paper. The tables below link the statements to their formal declarations. No module or declaration name carries a statement number. Each result has a scientific name, and the module `MostLikelyDelaunay/Results.lean` restates under these names, in the namespace `MostLikelyDelaunay.Results`, every numbered statement, both algorithms and the unnumbered claims of Table 4 of Section 15. Each of its 109 theorems has the statement of the underlying declaration, copied from the source together with the section variables and the `open` commands in force there, and its proof is that declaration applied to the hypotheses. The two definitions, condition (L) and the transition table of Algorithm 2, are restated with `abbrev`. A restatement therefore adds no hypothesis, and `#print axioms` reports the same axioms for it as for the underlying declaration. The tables below form the dictionary between the paper and the development.

Module names describe their content, and later modules build on earlier ones. Names in the column *Results name* are relative to the namespace `MostLikelyDelaunay.Results`, and all other declaration names below are relative to the namespace `MostLikelyDelaunay`. The final hardness theorems are in `HardnessTheorems` and `ComplementsHull`, the two complexity premises in `ClassicalHypotheses` and the Voronoi duality premise in `VoronoiType`, the notion of NP-hardness for search problems in `HardnessCore`, the Delaunay search problems in `HardnessSearch` and the hull search problems of Theorem 8 in `HullHardnessWords`, and the machine model in `WordMachine`, `ClassesNative` and `DeterministicClass`. In the text, a name of the column *Results name* carries the prefix `Results.`.

Some source headers describe a proof by its mathematical task. These topics occur in the following sections.

| Topic named in the source | Location in the paper |
|---|---|
| Coordinates for the cycles and bridges | 4.1.1. From graph vertices to cycles of circles |
| Certified probability intervals for four Gaussian sites | 2.1. Four sites and ten possible outcomes |
| Counting labelled triangulations and breaking ties by perturbing the centres | 2.2. How many types can outrank the centre triangulation? |
| Uniform convergence of test densities | 8.1. Bounded responses and weight bounds |
| Combinatorial proof of the sign-correlation expansion | 8.2. Cycle agreement and decoding a maximum independent set |

## What is verified

The first table lists every numbered statement and both algorithms, in the order of the paper, with the names that restate them in `Results`, the underlying declarations, their premises and main hypotheses, and the level at which the statement is proved. IS and SS abbreviate the classical premises `ClassicalHypotheses.IndependentSetHard` and `ClassicalHypotheses.SubsetSumHard`, described in the section on classical hypotheses, and the levels are defined in the section on conventions. When several declarations appear for one statement, they prove the parts of the statement together, and the premises and the level of the statement are given in its first row. The section on proofs that follow another route describes the general forms of Lemma 17 and Proposition 18 and the parameters of the formal proofs of Theorems 10 and 20.

| Statement | Results name | Underlying declaration | Premises and hypotheses | Level |
|---|---|---|---|---|
| Prop. 1. Four-site probability bounds | `four_site_centre_type` | `GaussianFourSites.four_site_centre_type` | none | analysis |
|  | `quadrilateral_types_outrank_centre_type` | `GaussianFourHull.quadrilateral_types_outrank_centres` |  |  |
|  | `four_site_hull_type_probability` | `GaussianFourHull.hull_type_probability` |  |  |
| Prop. 2. The rank of the centre triangulation | `centre_rank` | `CentreRank.centre_rank` | none (all sufficiently large n) | analysis |
| Prop. 3. Sorting Gaussian means on the line | `sorted_means_half_approximation` | `LineTheorem.sorted_means_half_approximation` | common positive variance; rational means | analysis and machine |
|  | `sorted_means_half_approximation_sites` | `LineTheorem.sorted_means_half_approximation_sites` |  |  |
|  | `sorted_order_half_approximation` | `LineProposition.approximation` |  |  |
|  | `sorted_order_optimal_symmetric_means` | `LineProposition.symmetric_optimal` |  |  |
|  | `sorted_order_optimal_four_sites` | `LineProposition.four_optimal` |  |  |
| Thm. 4. Gaussian Delaunay search in the plane | `gaussian_mode_search_np_hard` | `HardnessTheorems.gaussian_mode_search_np_hard` | IS; standard planar Gaussian law; centres in general position (promise) | machine |
|  | `gaussian_decaying_factor_search_np_hard` | `HardnessTheorems.gaussian_decaying` |  |  |
| Lem. 5. Cycles of tangent circles and their contacts | `contact_layout` | `GridRawContactGeometry.contact_layout` | simple cubic graph, combinatorially planar; the machine version also takes law constants valid for ν and μ (`SingleSchedule.Valid`), because its routine also writes the field marks and the query of Algorithm 1 | cost model (`Results.contact_layout`) and machine (`Results.contact_layout_machine`) |
|  | `contact_layout_machine` | `GridTheorem.from_graph` |  |  |
| Lem. 6. Rational completion of the subdivision | `cell_completion` | `CompletionCells.cell_completion` | decision cells (`CompletionCells.Decision`) | machine |
| Lem. 7. Local geometric stability | `local_stability` | `LocalStability.local_geometric_stability` | projections with bounded strip mass (`Strip.BoundedStrips`) | analysis and machine |
|  | `local_stability_machine_output` | `StabilityMachine.prints` |  |  |
|  | `local_stability_machine_time` | `StabilityMachine.bit_time` |  |  |
| Thm. 8. The most probable convex hull | `hull_mode_search_np_hard` | `ComplementsHull.hull_mode_search_np_hard` | SS for NP-hardness (the one-call reduction itself is unconditional); rational centres and positive rational scales | machine |
|  | `hull_label_search_np_hard` | `HullHardnessLabels.hull_label_search_np_hard` |  |  |
|  | `hull_cyclic_order_search_np_hard` | `HullHardnessBoundary.hull_cyclic_order_search_np_hard` |  |  |
|  | `hull_one_call_reduction` | `ComplementsHull.hull_one_call_reduction` |  |  |
| Def. 9. Logarithmic tail condition | `LogarithmicTailCondition` | `LogConfinement.TailLaw` | definition of (L) | definition |
| Thm. 10. Delaunay hardness for radial laws | `radial_mode_search_np_hard` | `HardnessTheorems.radial_mode_search_np_hard` | IS; measurable bounded radial density; (L); general-position promise | machine |
| Prop. 11. Confining independent displacements | `confinement_criterion` | `LogConfinement.confinement_criterion` | any probability law on a real normed space | analysis |
|  | `confinement_independent_copies` | `LogConfinement.independent_copies` |  |  |
| Lem. 12. Uniform convergence of the test density | `near_density_symmetric_continuous` | `DensityUniformLimit.symmetric_continuous_density` | measurable bounded density; the first name also assumes a symmetric law | analysis |
|  | `near_density_uniform_limit` | `DensityUniformLimit.uniform_limit` |  |  |
|  | `near_density_window` | `UniformDensity.uniform_window` |  |  |
| Lem. 13. Bounds on the comparison weights | `weight_bounds` | `ScalarWeights.weight_bounds` | bounded density, symmetric law | analysis |
| Lem. 14. Expansion of a block and an isolated cycle | `block_expansion` | `BridgeExpansion.normalized_block_bound` | parameters of `FixedBridges.Parameters` | analysis |
|  | `zero_field_cycle_expansion` | `CycleFormula.zero_field_cycle` |  |  |
|  | `zero_field_cycle_reversal` | `CycleFormula.reversal` |  |  |
|  | `field_change_bound` | `FieldPerturbation.small_field_change` |  |  |
|  | `field_phase_gap` | `FieldGap.phase_gap` |  |  |
| Lem. 15. The block probability gap | `block_gap` | `ScalarBlock.gap` | hypotheses of the lemma | analysis |
| Alg. 1. Single-query reduction for radial laws | `radial_one_call_reduction` | `RadialHardness.radial_one_call_reduction` | measurable bounded radial density; (L); no classical premise | cost model and machine |
| Lem. 16. Disjoint disks for the sites of one block | `local_disks` | `DisksRational.rational_local_disks` | one copy of the candidate list of Thm. 10 with rational R ≥ 1 and 0 < τ < 1 (the second name fixes R = 2^s), and its r copies in Thm. 20 (the third name) | analysis |
|  | `local_disks_dyadic` | `StandaloneConstruction.construction_local_disks` |  |  |
|  | `local_disks_repeated` | `StandaloneAmplified.repeated_local_disks` |  |  |
| Lem. 17. A product bound for unaffected blocks | `block_product_bound` | `DisksRational.rational_block_product_bound` | as Lem. 16, with unit projections of ν with a common law; the fourth name holds for any family of separated blocks with independent measurable sign vectors, the site incidences of the construction and the reading properties outside N from Lem. 16 and Lem. 7(3) | analysis |
|  | `block_product_bound_dyadic` | `StandaloneConstruction.construction_block_product_bound` |  |  |
|  | `block_product_bound_repeated` | `StandaloneAmplified.repeated_block_product_bound` |  |  |
|  | `block_product_bound_layout` | `StandaloneLayout.block_product` |  |  |
| Prop. 18. Upper and lower bounds for the corrected output | `failure_bound` | `StandaloneEveryGraph.failure_bound_every_graph` | measurable bounded radial density and (L), for the instances of Thms. 10 and 20 (`failure_bound`, `repeated_failure_bound`); law constants valid for ν and μ (`SingleSchedule.Valid`), unit projections of ν with a common law, ν ≪ volume and (L) (`failure_bound_any_copies`); unit projections with a common law of bounded density and ν ≪ volume, any R = 2^s, rational τ in (0, 1] and gap β (`failure_bound_general`, `failure_bound_general_copies`); independent measurable sign vectors with the site supports of the construction for the two layout names. The upper bound uses the gap and sign-reading properties outside N and adds P(N). The lower bound uses stability for equal signs outside N when no site is large and subtracts P(N) | analysis |
|  | `repeated_failure_bound` | `StandaloneEveryGraph.repeated_failure_bound_every_graph` |  |  |
|  | `failure_bound_any_copies` | `StandaloneAmplifiedFailure.repeated_failure_bound` |  |  |
|  | `failure_bound_general` | `StandaloneFailureBound.general_failure_bound` |  |  |
|  | `failure_bound_general_copies` | `StandaloneAmplifiedFailure.general_failure_bound` |  |  |
|  | `failure_upper_bound_layout` | `StandaloneLayout.failure_upper` |  |  |
|  | `failure_lower_bound_layout` | `StandaloneLayout.failure_lower` |  |  |
| Prop. 19. Certification with a finite second moment | `one_block_certified` | `OneBlock.one_block_certified` | finite second moment; the last three names concern the standard Gaussian | analysis |
|  | `gaussian_one_block_certified` | `SingleGaussian.one_block` |  |  |
|  | `gaussian_squared_density_integral` | `SingleGaussian.squaredensity` |  |  |
|  | `gaussian_second_moment` | `SingleGaussian.second` |  |  |
| Thm. 20. Hardness of relative approximation | `radial_constant_factor_search_np_hard` | `HardnessTheorems.constant_factor_search_np_hard` | IS; hypotheses of Thm. 10; 0 < c ≤ 1 | machine |
|  | `radial_inapproximable_unless_p_eq_np` | `DeterministicTheorems.radial_unless_p_eq_np` |  |  |
|  | `radial_scheme_implies_p_eq_np` | `DeterministicTheorems.scheme_np_eq_p_radial` |  |  |
|  | `radial_randomized_factor_implies_np_eq_rp` | `RandomizedCollapse.constant_np_eq_rp` |  |  |
| Thm. 21. Delaunay hardness for elliptic laws | `elliptic_mode_and_factor_search_np_hard` | `HardnessTheorems.elliptic_mode_search_np_hard` | IS; fixed invertible M; rotation-invariant law with (L) and bounded projection density | machine |
|  | `elliptic_inapproximable_unless_p_eq_np` | `DeterministicTheorems.elliptic_unless_p_eq_np` |  |  |
|  | `elliptic_randomized_factor_implies_np_eq_rp` | `EllipticRandomized.randomized` |  |  |
| Lem. 22. Coupling after Gaussian quantile rounding | `quantile_coupling` | `QuantileCouplingLemma.quantile_coupling` | q ≥ 2; rational representatives inside the cells | analysis and machine |
| Thm. 23. An additive approximation by sampling | `additive_sampling_guarantee` | `AdditiveSampling.additive_sampling_guarantee` | 0 < ε ≤ 1 and 0 < δ < 1; any rational covariance factors | machine |
|  | `additive_sampling_realizations` | `ComplementsAdditive.additive_sampling_realizations` |  |  |
| Alg. 2. Sampling a complete list of labelled faces | `additiveSamplingMachine` | `SamplingMachine.machine` | as Thm. 23 | machine |
|  | `additive_sampling_guarantee` | `AdditiveSampling.additive_sampling_guarantee` |  |  |
| Prop. 24. Relative approximation given a lower bound | `relative_search_with_lower_bound` | `Promises.relative` | supplied lower bound in the first regime; invertible factors in the second | machine |
|  | `relative_search_general` | `PromisesGeneral.relative` |  |  |
| Prop. 25. Recovery of the unique mode from a frequency gap | `ideal_histogram_recovery` | `PromisesIdeal.ideal` | promised relative gap | analysis and machine |
|  | `histogram_recovery_machine` | `Promises.recovery` |  |  |

Algorithm 1 also runs as transition tables inside `Results.radial_mode_search_np_hard`, and `Results.additive_sampling_guarantee` states the specification of the transition table `Results.additiveSamplingMachine` of Algorithm 2. The development also proves unnumbered claims of the paper. The next table lists them with the place where they appear, so that each claim can be found in the text and in the development. The claim on decreasing factors uses `Results.elliptic_mode_and_factor_search_np_hard` for elliptic laws, which also restates Theorem 21.

| Claim | Place | Results name | Underlying declaration | Premises and hypotheses | Level |
|---|---|---|---|---|---|
| Hull edges are the pairs in exactly one face | Sec. 1 | `hull_edge_iff_single_face` | `ComplementsHullEdges.observed_hull_edge_iff` | general position, at least three sites | analysis |
|  |  | `hull_edges_determined_by_type` | `ComplementsHullEdges.hull_determined` |  |  |
| General position almost surely | Sec. 1, Sec. 11 | `general_position_almost_surely` | `Diffuse.general_position` | unit projections with a common law of bounded density; image under an invertible M | analysis |
| Factor 1/2 for Gaussian sites | Sec. 1 | `gaussian_half_factor_search_np_hard` | `HardnessTheorems.gaussian_half` | IS | machine |
| Small noise and the stable regime | Sec. 2, Sec. 12 | `small_noise_centre_mode` | `Stability.small_noise_mode` | generic centres | analysis |
|  |  | `gaussian_small_noise_centre_mode` | `Stability.gaussian_small_noise` |  |  |
|  |  | `stable_regime_centre_type` | `Stability.stable_regime` |  |  |
|  |  | `uniform_disk_stable_regime` | `Stability.uniformDisk_stable` |  |  |
| Gaussian translation bound | Sec. 2 | `gaussian_translation_total_variation` | `Translation.total_variation` | none | analysis |
|  |  | `gaussian_translation_chain` | `Translation.translation_chain` |  |  |
|  |  | `gaussian_translation_type_bound` | `Translation.pinsker_types` |  |  |
| Moving the centres of Prop. 1 | Sec. 2 | `four_site_centre_perturbation` | `RemarksPerturbation.remark` | joint displacement of the four centres in ℝ⁸ below 0.23 (gap m < 0.23²), with D inside ABC | analysis |
|  |  | `four_site_centre_perturbation_constant` | `Translation.remark_constant` |  |  |
| Centre or samples after Prop. 2 | Sec. 2 | `centre_or_samples_rule` | `RemarksSampling.remark` | none | analysis |
| Cauchy law and slow tails | Sec. 8 | `cauchy_tail_ratio_tendsto_zero` | `CauchySeparation.cauchy_ratio_tendsto` | none | analysis |
|  |  | `log_tail_bridge_weight_comparable` | `CauchyLogTails.log_comparable` |  |  |
| Negative remarks on projections and linear maps | Sec. 8, Sec. 11 | `asymmetric_zero_field_marginal` | `NegativeScalar.unbalanced_block` | none | analysis |
|  |  | `no_common_projection_scale` | `NegativePlanar.shapes_differ` |  |  |
|  |  | `stretch_flips_incircle` | `NegativePlanar.stretch_flips` |  |  |
| Factor 2^(-n^(1-ε)) for radial and elliptic laws | Sec. 10.2, Sec. 11 | `radial_decaying_factor_search_np_hard` | `HardnessTheorems.decaying_factor` | IS; hypotheses of Thm. 20 (radial names) or of Thm. 21 (elliptic name); 0 < ε < 1 | machine |
|  |  | `elliptic_mode_and_factor_search_np_hard` | `HardnessTheorems.elliptic_mode_search_np_hard` |  |  |
|  |  | `radial_decaying_factor_implies_p_eq_np` | `DeterministicTheorems.decaying_np_eq_p` |  |  |
|  |  | `radial_randomized_decaying_factor_implies_np_eq_rp` | `RandomizedCollapse.decaying_np_eq_rp` |  |  |
| Sorting with O(n log n) comparisons and the unique oriented mode | Sec. 1, Sec. 3 | `merge_sort_comparisons` | `SortingLower.merge_sort_comparisons` | distinct keys for sorting; distinct means for the oriented mode | analysis |
|  |  | `merge_sort_sorts` | `SortingLower.merge_sort_sorts` |  |  |
|  |  | `unique_oriented_mode` | `SortingStrict.unique_mode` |  |  |
|  |  | `oriented_mode_iff_sorted` | `SortingStrict.mode_iff` |  |  |
| Example laws | Sec. 11, Sec. 12 | `cauchy_one_call_reduction` | `LawsCauchy.cauchy_one_call_reduction` | none (NP-hardness for these laws uses IS through Thms. 10, 20 and 21) | analysis and cost model |
|  |  | `cauchy_factor_reductions` | `LawsCauchy.cauchy_factor` |  |  |
|  |  | `uniform_disk_factor_reductions` | `LawsDisk.uniformDisk_factor` |  |  |
|  |  | `beta_tail_law_admissible` | `HeavyTailsBeta.admissible` |  |  |
|  |  | `log_tail_law_admissible` | `HeavyTailsLog.admissible` |  |  |
|  |  | `gaussian_covariance_elliptic_reductions` | `LawsGaussian.gaussianCov_elliptic_reductions` |  |  |
|  |  | `radial_laws_elliptic_hypotheses` | `LawsRadial.elliptic_of_radial` |  |  |
|  |  | `sqrt_law_elliptic_hypotheses` | `LawsSqrt.sqrtLaw_elliptic` |  |  |
|  |  | `beta_tail_law_no_positive_moment` | `HeavyTailsBeta.not_integrable` |  |  |
|  |  | `sqrt_law_density_unbounded` | `LawsSqrt.sqrtLaw_unbounded` |  |  |
|  |  | `singular_law_mutually_singular` | `HeavyTailsSingular.mutuallySingular` |  |  |
|  |  | `singular_law_elliptic_reductions` | `HeavyTailsSingular.singular_elliptic_reductions` |  |  |
|  |  | `radial_hypotheses_scaling` | `LawsScaling.radial_smul` |  |  |
|  |  | `elliptic_reductions_scaling` | `LawsScaling.elliptic_reductions_smul` |  |  |
| Deterministic enumeration | Sec. 13.2 | `deterministic_enumeration` | `DeterministicMachine.deterministic` | none | machine |
|  |  | `deterministic_enumeration_time` | `ComplementsAdditive.deterministic_time` |  |  |

A few further results of the development are extensions that the paper does not state, and no statement of the paper depends on them. For standard Gaussian displacements, `GaussianGap.gaussian_single_block_gap` gives a single-block gap with the explicit fraction t²/10, and Section 4 proves a gap of the same order b t² by another argument. `VoronoiSearch` and `ComplementsVoronoi` transfer exact and relative hardness to complete labelled Voronoi diagrams. `Variances.sorting_fails` shows that unequal variances break the sorting argument of Section 3, `SortingLower.worst_theta_rat` adds the matching lower bound of Θ(n log n) comparisons for sorting, and `RemarksSampling.coordinate_bits` shows that the centres of Proposition 2 have coordinates of O(n log n) bits.

## Classical hypotheses

The development assumes two results from the complexity literature and one classical geometric fact. Each is a named proposition that appears as an explicit premise in the statement of every theorem that uses it. The axiom lists that `check.py` checks, and that its option `--report-dir` saves in `axioms.txt`, therefore contain only the standard axioms of Lean, while the premises stay visible in the statements. The module `ClassicalHypotheses` states the two complexity premises. Their relation to the cited theorems is as follows. A formal derivation would need the Cook–Levin theorem and the cited reductions written as transition tables.

- `ClassicalHypotheses.IndependentSetHard` (IS). Maximum independent set is NP-hard on simple cubic planar graphs: every language in NP reduces, by a transition table, to the problem of deciding whether a graph given by its edge list has an independent set of at least k vertices. The source is B. Mohar, *Face covers and the genus problem for apex graphs*, J. Combin. Theory Ser. B 82 (2001), 102–117, Theorem 4.1(a), which proves NP-hardness on the subclass of 2-connected cubic planar graphs and hence on the whole class. Theorems 4, 10, 20 and 21, the factor 1/2, the decreasing factors and the corollaries about P, NP and RP use this premise. The declarations for the example laws of Sections 11 and 12 carry no premise. They check the hypotheses of Theorems 10, 20 and 21 or build their reductions, so NP-hardness for these laws uses IS through those theorems. In the formal statements the premise is written out as its definition, `NativeHard MachineModel.basis OneCallDecision.yes`, which reads `NativeHard basis yes` where the namespaces `MachineModel` and `OneCallDecision` are open.
- `ClassicalHypotheses.SubsetSumHard` (SS). Subset Sum with positive items a_1, …, a_m and a target 1 ≤ T ≤ A = a_1 + … + a_m, with all numbers in binary, is NP-hard. The source is R. M. Karp, *Reducibility among combinatorial problems*, in *Complexity of Computer Computations*, Plenum Press (1972), 85–103, problem 18. Membership of this problem in NP is proved (`ClassicalHypotheses.subsetSum_mem_nativeNP`), so the premise amounts to NP-completeness (`ClassicalHypotheses.subsetSumHard_iff_complete`). Only Theorem 8 uses it, and its one-call reduction from Subset Sum (`ComplementsHull.hull_one_call_reduction`) holds with no premise at all.
- `VoronoiType.VoronoiDuality`. For at least three sites with no three collinear and no four cocircular, the vertices, edges and unbounded rays of the Voronoi diagram correspond to the Delaunay triangles, to the pairs of triangles sharing two labels and to the label pairs contained in a single triangle. The references are B. Delaunay, *Sur la sphère vide* (1934), and F. Aurenhammer, *Voronoi diagrams: a survey of a fundamental geometric data structure*, ACM Computing Surveys 23 (1991), Section 1.2.4. The premise serves only the geometric reading of labelled Voronoi diagrams (`VoronoiType.observed_geometric`) in the Voronoi extension described above, which the paper does not state, so no statement of the paper depends on it.

The faces of a plane embedding provide the dart labels in the formal definition of planarity. Mohar's two-connected cubic graphs therefore belong to the formal input class, and complementing a vertex cover gives an independent set with the complementary size threshold. In Karp's reduction from Exact Cover, the digit for each element records its membership in a chosen set. The base is one larger than the number of sets, so summing the chosen items gives the target with all digits equal to one exactly for an exact cover. Empty sets can be removed. An element in no set gives a no-instance. On a nonempty remaining universe the items are positive and the target lies between one and their sum. The empty universe can be handled separately.

## Conventions

Four conventions fix the meaning of the formal statements. The first one also defines the levels used in the tables, and the other three concern the input graphs, the queries and the outputs of the search problems.

**Machine model.** Inputs are binary words, and rationals are written in binary. Running time is measured on finite transition tables over three tapes with a built-in clock: each table halts within a number of steps bounded by a polynomial in its input length, and the polynomial is part of the table (`WordMachine`). The classes P, NP and RP are defined with these tables (`DeterministicClass.NativeP`, `ClassesNative.NativeNP` and `ClassesNative.NativeRP`). A search problem is NP-hard (`HardnessCore.SearchHard`) when every language in NP reduces to it with one call to a solver. One table writes the query from the input, a second table decides membership from the input and the reply, the decision must be correct for every acceptable reply, so a solver may break ties arbitrarily, and some acceptable reply of polynomial length must exist. The level *machine* refers to this model. The level *cost model* refers to programs whose bit operations are counted by an explicit cost function of the development, with a proved polynomial bound. The level *analysis* refers to statements about probabilities, geometry or combinatorics that make no claim about running time.

**Planarity.** Planarity is combinatorial. A graph is planar when each connected component has a labelling of its darts by faces that agrees with a cyclic order of the three darts at every vertex and satisfies Euler's relation (`BitGridInputEmbedding.Spherical`), that is, a rotation system of genus zero. The faces of a plane drawing provide such a labelling, so this class contains the graphs of Mohar's theorem. The equivalence with topological planarity is outside the development.

**Promises.** The Delaunay search problems are promise problems: their queries consist of rational centres in general position, with no three collinear and no four cocircular, and every reduction writes only such queries. In the hull problems of Theorem 8, every site has a rational centre and a positive rational scale.

**Types.** The type of a configuration is formalized as its set of label triples whose open circumdisk contains no site (`LocalFaces.labelledTriangles`). In general position these triples are the Delaunay triangles, and every displacement law considered here puts probability one on general position.

## Proofs that follow another route

Four statements are proved by a route different from the one in the paper, and a few proofs replace an intermediate estimate by another one with the same conclusion. The statements themselves are unaffected, and this section lists the differences so that a reader comparing a printed proof with the formal development knows where they diverge.

Lean derives Theorem 4 from the reductions for radial laws applied to the standard Gaussian, as shown in Section 6. The standard planar Gaussian has a bounded radial density and satisfies (L), so Theorem 10 gives the exact mode (`HardnessTheorems.gaussian_mode_search_np_hard`), and the replication argument of Section 10.2, which also proves Theorem 20, gives the factor 2^(-n^(1-ε)) (`HardnessTheorems.gaussian_decaying`). The direct argument of Section 4, which differentiates Gaussian orthant probabilities, is therefore outside the development, together with Sheppard's closed-form correlation recalled at the start of Section 7. The radial reductions already contain the standard Gaussian, so this route needs no formalization of Sheppard's formula or of the derivatives of Gaussian orthant probabilities.

Theorem 8 is proved for the construction of Section 5 with a different calibration, defined in `HullBudgetParams` and `HullSpec`. With m items of total weight A and N = 2m+4 sites, the formal proof keeps the values of Section 5 for U = 100(m+1)², k = 16(U² + m + ⌈log₂(A+1)⌉ + 32), λ = 2^(-k), ρ = 1/(100U) and the scale cap s_max = ρ/(16k), and it replaces the error unit β = λ⁴ of Section 5 by β = 2^(-m) λ²/(2^16 N²), the unit for which 2^11 N² units fill G/4 exactly. With this unit the transition tables evaluate every quantity with the precision q₁ below, and the accounting also covers the rounding of the centres that they compute. Every evaluation and bisection uses the binary precision q₁ = m + 2k + 16 + 2⌈log₂(N+1)⌉, which satisfies 2^(-q₁) ≤ β, and the shifts d_i may lie anywhere in [-1/4, 1/4]. With these constants the development shows that the errors of the calibration, of the rounding of the candidate centres and of the perturbation of the polygon vertices keep every canonical hull probability within G/4 = 2^11 N² β of its ideal score, where G = 2^(-m) λ²/8 is the score gap of Section 5, and that all noncanonical outputs together have probability below 2^(-m-4). The preparation of the instance in polynomial time is `HullPrepareMachine.prepare_halts`, and its accuracy is `HullPrepareSpec.prepare_spec`. The calibration printed in Section 5, with β = λ⁴ and the bound (5m+4)β < G/4, is therefore not checked.

Among the intermediate estimates, the lower bound on the modal probability in Proposition 2 comes from confining the sites to boxes of a grid and counting their possible neighbours, without Tutte's count of planar maps, which would need a formal enumeration of planar maps. In Lemma 7 the bounds r_* and C_P are explicit formulas in the bit widths of the input, because the machine of the lemma prints them. The deterministic enumeration uses a grid with a power of two q < 8n⁴/ε cells per coordinate in place of q = ⌈2n⁴/ε⌉, so that every grid point has an exact binary representation, and `ComplementsAdditive.deterministic_time` recovers the running time (n/ε)^O(n) poly(L) stated in Section 13.2. Some formal statements are slightly stronger than the printed ones. Lemma 6 bounds the number of sites by 8M+4, Theorem 20 also allows c = 1, Theorem 23 and Lemma 22 hold without invertible covariance factors, and Proposition 11 holds for laws on any real normed space.

Section 9.1 states Lemmas 16 and 17 and Proposition 18 for the two configurations that the reductions build, one copy of the candidate list and its r copies, and the formal versions cover both for every radius R = 2^s and every rational tolerance τ (`Results.local_disks_dyadic`, `Results.local_disks_repeated`, `Results.block_product_bound_dyadic`, `Results.block_product_bound_repeated`, `Results.failure_bound_general` and `Results.failure_bound_general_copies`); the versions of the first two lemmas for one copy also allow any rational R ≥ 1. For separated blocks with independent measurable sign vectors supported on the sites of the construction, (27) restricts the event to the complement of N (`Results.block_product_bound_layout`). The sign-reading properties used here follow from Lemma 16 and part 3 of Lemma 7. Given the gap on incorrect vectors, the first bound in (28) adds P(N) (`Results.failure_upper_bound_layout`). The second bound subtracts P(N). It uses stability of the complete type for equal linear sign vectors outside N when no site is large (`Results.failure_lower_bound_layout`).

The formal proofs of Theorems 10 and 20 use the same constructions with other parameters. The machine-level proof of Theorem 10 (`Results.radial_mode_search_np_hard`) runs the repeated construction of Theorem 20 with c = 1 (`RepeatedSchedule.plan`), and the one-copy reduction of its printed proof is `Results.radial_one_call_reduction` together with `Results.failure_bound`. Both formal proofs compute the number of copies, the tolerance τ and the truncation index by their own formulas from an upper bound on m, and reach correctness through `AmplifiedFaces.maximum_of_qualified_faces`. For elliptic laws the formal proof of Theorem 21 carries out the transferred steps in its own modules. These choices serve the machine-level proofs. The transition tables compute every parameter by a closed formula in the size of the input before they build the instance, so the cell count enters through the explicit polynomial upper bound `Suitable.budget` and the number of copies is an integer multiple of the denominator of β, which avoids computing a rational ceiling. One verified construction with a target factor c then serves Theorems 10 and 20 and the decreasing factors, and the exact mode is its case c = 1. The printed proofs use the smallest values that suffice, which keeps their arithmetic short, and the formal proofs check the inequalities that their own values need.

## What is not formalized

A few claims of the paper lie outside the development, either because they are empirical or because the development proves the corresponding statements by another route. They are listed here so that the coverage of the tables can be read precisely. Beyond these cases, unnumbered remarks of the paper are covered only where the second table lists them.

- The sampling experiment of Fig. 3(b), described with the four-site data, with its counts and frequencies, is empirical. The certified probability intervals of Proposition 1 are formalized.
- The direct Gaussian argument of Section 4, with Sheppard's closed-form correlation, is outside the development, and the radial route described above proves Theorem 4.
- The elliptic analogue of Proposition 19 at the end of Section 11 is outside the development, and NP-hardness for these laws follows from Theorem 21 through the candidate lists.
- The derivations of the two complexity premises from the cited theorems, and the equivalence between combinatorial and topological planarity, remain informal.

## How to check

The check needs git, Python 3 with its standard library, and elan, the Lean version manager (https://github.com/leanprover/elan). In this folder, elan reads `lean-toolchain` and installs Lean 4.34.1, and Lake reads `lake-manifest.json`, which fixes Mathlib at the revision `d13f23b723b8a846827a245b89c10fc7d3f11612` and each of its dependencies at its own recorded revision. The commands below download the compiled Mathlib and then run the independent check.

```sh
lake exe cache get
lake env python verification/check.py --jobs 1
```

Use `python3` where `python` is not Python 3. The command `lake build` compiles the 1372 modules into the build directory of Lake and can be skipped, because `check.py` compiles everything again. The checker first verifies that every file in `MostLikelyDelaunay/` is reached from `MostLikelyDelaunay.lean`, that no module of `MostLikelyDelaunay/` contains the words `sorry`, `admit`, `axiom`, `native_decide` or `unsafe` anywhere in its text, that `verification/Axioms.lean` lists exactly the public theorems of the sources, and that the Lean version matches `lean-toolchain`. It then compiles every module in dependency order into a new temporary directory with warnings treated as errors, runs `verification/Axioms.lean`, and accepts only `propext`, `Classical.choice` and `Quot.sound` as axioms. A successful run ends with the line

```text
Verified 5929 public theorems. Axioms: Classical.choice, Quot.sound, propext
```

The option `--jobs` sets the number of modules compiled at once, and `--jobs 1` keeps a single Lean process running at any time. The option `--lean` selects the Lean executable, and `--report-dir DIR` writes the full axiom report `axioms.txt` and a file `verification.json` with the SHA-256 of every source.
