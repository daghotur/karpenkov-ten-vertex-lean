# Formalization of Strong Incidence Equations and Self-Stress Strata for Karpenkov's Ten-Vertex Framework

A complete, axiom-clean **Lean 4** formalization (`leanprover/lean4:v4.34.0`, `Mathlib v4.34.0`) of:

- *Strong incidence equations and self-stress strata for Karpenkov's ten-vertex framework*,

which resolves Problem 8 of O. Karpenkov (*Open problems on configuration spaces of tensegrities*, Arnold Math. J. 4(1), 2018) and refutes Conjecture 8.6 (Conjecture 1 in `arXiv:1512.02563v1`) of O. Karpenkov (*The combinatorial geometry of stresses in frameworks*, Discrete Comput. Geom. 65(1), 2021, 43–89).

---

## Verification Summary

- **Codebase**: 20,438 lines across 12 Lean 4 modules.
- **Build**: `lake build` succeeds with **0 errors and 0 warnings**.
- **Trust base**:
  - **0 `sorry`**, **0 custom `axiom`**, **0 `native_decide`**, **0 `admit`**.
  - All finite determinant and rank certificates (Appendix A, Tables 1–4) are verified inside the Lean kernel via explicit PLU certificates over $\mathbb{Z}$ and $\mathbb{F}_{1000003}$.
  - `#print axioms Karpenkov.theorem_1_1` reports only the three standard Lean axioms: `[propext, Classical.choice, Quot.sound]`.

---

## Main Results Formalized (`Karpenkov.theorem_1_1`)

The 10-vertex, 17-edge graph $G$ has vertex set $\{0, \dots, 9\}$ and edge order (Eq. 1.1):
```text
01, 12, 23, 34, 45, 56, 67, 07, 05, 14, 27, 36, 58, 78, 19, 39, 89
```
with four degree-4 anchor vertices $\{1, 3, 5, 7\}$ and six degree-3 vertices $\{0, 2, 4, 6, 8, 9\}$. Deleting the four anchors leaves five components $\{0\}, \{2\}, \{4\}, \{6\}, \{8, 9\}$, proving $G$ is non-Hamiltonian.

The top-level master theorem [`Karpenkov.theorem_1_1`](Karpenkov.lean#L74-L173) bundles all parts of **Theorem 1.1** together with **Remarks 3.1, 3.2, and 5.4**:

1. **Theorem 1.1(1) — Strong incidence equations for the self-stress locus**:
   - An explicit finite system `system2730` of $\binom{10}{4} \cdot 13 = 2730$ strong projective geometric equations (built solely from join $\vee$, meet $\wedge$, and terminal incidence relations under Karpenkov's $\top$/`true` convention) cuts out $\{F = 0\}$ identically on all of $(\mathbb{R}^2)^{10}$, including frameless placements (via **Lemma 4.1**) and placements with coincident vertices:
     $$\operatorname{solutionSet}(\texttt{system2730}) = \{P \in (\mathbb{R}^2)^{10} \mid F(P) = 0\} = \{P \in (\mathbb{R}^2)^{10} \mid W(P) \ne 0\}.$$

2. **Theorem 1.1(2) — Absolute irreducibility and codimension-one self-stress strata**:
   - Both the multihomogeneous White–Whiteley pure condition $F^h$ ($\deg 24$, multidegree $(2,3,2,3,2,3,2,3,2,2)$) and its affine specialization $F$ ($\deg 16$) are irreducible over every field of characteristic $0$ (**Lemma 5.1**), in particular over $\mathbb{C}$ and $\mathbb{R}$.
   - The full-support rank-16 locus
     $$\mathcal{U} = \{P \in (\mathbb{R}^2)^{10} \mid \operatorname{rank} R(P) = 16,\; \operatorname{rank} R_{-e}(P) = 16\ \forall e \in E(G)\}$$
     is nonempty ($P(20) \in \mathcal{U}$), equals the Gram-adjugate semialgebraic locus $\{\det(R R^\top) = 0,\; C_{ee} > 0\ \forall e\}$ (Eq. 5.1), and is smooth in $\{F = 0\}$ everywhere (**Lemma 5.3**, using **Lemma 5.2**).
   - A self-stress stratum (`IsStratum`) is defined literally as a maximal connected subset of $(\mathbb{R}^2)^{10}$ whose stress spaces are pairwise equivalent by sign-preserving homeomorphisms (`StressSpace P ≃ₜ StressSpace Q`).
   - Every connected component of $\mathcal{U}$ (equivalently of each normalized sign class $\mathcal{U}_\sigma$) is a self-stress stratum, and every stratum meeting $\mathcal{U}$ is a connected component of $\mathcal{U}$.
   - Every point $P \in \mathcal{U}$ has an open neighborhood $W \subseteq \mathbb{R}^{20}$ in which both $W \cap \mathcal{U}$ and $W \cap \operatorname{connectedComponentIn}(\mathcal{U}, P)$ are the real-analytic (`ContDiffOn ℝ ω`) graph of a function over an open ball in $\mathbb{R}^{19}$.
   - Every stratum outside $\{F = 0\}$ is open in $\mathbb{R}^{20}$ (dimension 20), and for **all 20 coordinate projections** $i_0 \in \{0,\dots,19\}$, $\{F = 0\} \setminus \mathcal{U}$ projects into the zero set of a nonzero 19-variable real polynomial (`exists_elim_poly_of_bad_locus_all`), ruling out any 19-dimensional graph in $\{F = 0\} \setminus \mathcal{U}$ — including inside $\operatorname{Sing}(F = 0)$ (`bad_locus_no_graph_19`).
   - $\mathcal{U}$ is also cut out by the Boolean combination of strong incidence systems: $P \in \mathcal{U} \iff P \in \operatorname{solutionSet}(\texttt{system2730}) \land \forall e,\; P \notin \operatorname{solutionSet}(\texttt{systemGMinusE}\ e)$.

3. **Theorem 1.1(3) — Refutation of Karpenkov's Conjecture 8.6 (Conjecture 1)**:
   - General position (`GPLocus`) is defined literally as Karpenkov's `[4, Def. 3.14]` (every simple cycle on $\le 9$ vertices has supporting lines in projective general position); for $G$, this automatically implies pairwise distinctness of all 10 vertices (`hasDistinctVertices_of_inGeneralPosition`).
   - Using the explicit rational family $P(m)$ converging to $P(19) \in \texttt{GPLocus}$ (with rank 16, zero stress on the 5 edges $58, 78, 19, 39, 89$, and non-parallelizable stress at $P(20)$ and for $0 < |m - 19| < \varepsilon$), the non-parallelizable general-position locus `NonParGPLocus` is **not relatively closed** in `GPLocus` (nor in `GPLocus ∩ {F = 0}`).
   - By **Lemma 2.1**, no closed set, no finite or arbitrary (possibly infinite) system of strong geometric equations, and no finite union of such systems can cut out `NonParGPLocus` inside `GPLocus`.

4. **Remarks 3.1, 3.2, and 5.4**:
   - **Remark 3.1**: $P(19) \in \texttt{GPLocus}$ is a **smooth** point of $\{F = 0\}$ lying outside $\mathcal{U}$ (`fderiv ℝ evalF (P_family 19) ≠ 0`).
   - **Remark 3.2**: Exact derivatives at $m = 19$:
     $$\left.\frac{d}{dm}(y_0(m) - x_0(m)^2)\right|_{m=19} = -\frac{13914688}{629163},$$
     $$(r'_{58}, r'_{78}, r'_{19}, r'_{39}, r'_{89})(19) = \left(-\frac{36043}{279628},\; \frac{11039}{279628},\; \frac{8113}{11871},\; -\frac{9044}{11871},\; \frac{133}{1319}\right).$$
     For small $\varepsilon > 0$, the two sides $19 - \varepsilon < m < 19$ and $19 < m < 19 + \varepsilon$ lie in $\mathcal{U} \cap \texttt{GPLocus}$ in **distinct** 19-dimensional strata, and $P(19)$ lies in the closure of **both** strata.
   - **Remark 5.4**: Positive dilations $t \cdot P(20)$ remain in the same stratum of $\mathcal{U}$ and converge to $0 \notin \mathcal{U}$; moreover $\mathcal{U}$ is not relatively closed in $\texttt{GPLocus} \cap \operatorname{Smooth}(F = 0)$ and cannot be expressed as a finite union of solution sets of strong geometric systems (finite or infinite).

---

## Theorem & Certificate Map

| Paper Statement | Lean 4 Theorem | Location |
|---|---|---|
| **Master bundle (Theorem 1.1 + Remarks 3.1, 3.2, 5.4)** | `Karpenkov.theorem_1_1` | [`Karpenkov.lean`](Karpenkov.lean#L74-L173) |
| **Theorem 1.1(1)** (2730 strong equations for $\{F=0\}$) | `Karpenkov.StrongEquations.strongEquations_theorem` | [`Karpenkov/StrongEquations.lean`](Karpenkov/StrongEquations.lean#L2224-L2245) |
| **Lemma 2.1** (closedness for finite & arbitrary strong systems) | `isClosed_solutionSet`, `isClosed_solutionSetOf`, `isClosed_iUnion_solutionSetOf` | [`Karpenkov/StrongEquations.lean`](Karpenkov/StrongEquations.lean#L236-L258) |
| Eq. (2.2), pure condition $F, F^h$, $GL_3$-covariance | `D_poly_eq`, `F_poly_isHomogeneous`, `Fh_poly_multihomog`, `Fh_gl3_covariance`, `evalF_eq_zero_iff_exists_stress` | [`Karpenkov/Rigidity.lean`](Karpenkov/Rigidity.lean#L695-L2604) |
| Non-Hamiltonicity of $G$ & odd 5-cycle | `Karpenkov.Graph.no_hamiltonian_cycle`, `oddCycle5_spec` | [`Karpenkov/Graph.lean`](Karpenkov/Graph.lean#L109-L229) |
| General position $\implies$ distinct vertices | `Karpenkov.Counterexample.hasDistinctVertices_of_inGeneralPosition` | [`Karpenkov/Counterexample.lean`](Karpenkov/Counterexample.lean#L2145-L2164) |
| **Theorem 1.1(3)** (refutation of Conjecture 8.6 / Conjecture 1) | `Karpenkov.Counterexample.theorem_1_1_part3` | [`Karpenkov/Counterexample.lean`](Karpenkov/Counterexample.lean#L2197-L2258) |
| Cube subgraph ranks (11 at $P(19)$, 12 at comparison) | `P19_cube_rank11`, `P_comp_cube_rank12` | [`Karpenkov/Counterexample.lean`](Karpenkov/Counterexample.lean#L1205-L1270) |
| **Remark 3.1** (smoothness at $P(19)$) | `Karpenkov.Counterexample.remark_3_1` | [`Karpenkov/Counterexample.lean`](Karpenkov/Counterexample.lean#L2286) |
| **Remark 3.2** (exact derivatives & two-sided distinct strata) | `Counterexample.remark_3_2`, `Strata.P_family_two_sides_distinct_strata` | [`Karpenkov/Counterexample.lean`](Karpenkov/Counterexample.lean#L2589-L2597), [`Karpenkov/Strata.lean`](Karpenkov/Strata.lean#L2631-L2790) |
| **Lemma 4.1** (frameless placement $\implies$ nonzero self-stress) | `Karpenkov.StrongEquations.no_frame_implies_stressed` | [`Karpenkov/StrongEquations.lean`](Karpenkov/StrongEquations.lean#L1878-L2219) |
| **Lemma 5.1** (absolute irreducibility of $F^h$ and $F$) | `lemma_5_1`, `Fh_K_irreducible`, `F_K_irreducible` | [`Karpenkov/Irreducibility.lean`](Karpenkov/Irreducibility.lean#L2182-L2489) |
| **Lemma 5.2** (3-point local velocity lemma) | `Karpenkov.Smoothness.lemma_5_2` | [`Karpenkov/Smoothness.lean`](Karpenkov/Smoothness.lean#L1115) |
| **Lemma 5.3** (smoothness of $\{F=0\}$ on $\mathcal{U}$) | `Karpenkov.Smoothness.lemma_5_3_smooth_on_U` | [`Karpenkov/Smoothness.lean`](Karpenkov/Smoothness.lean#L2121-L2190) |
| Eq. (5.1) ($\mathcal{U} = \{\det(RR^\top)=0,\; C_{ee}>0\}$) | `Karpenkov.Smoothness.U_locus_eq_gramAdj` | [`Karpenkov/Smoothness.lean`](Karpenkov/Smoothness.lean#L356-L373) |
| **Theorem 1.1(2)** (strata = connected components of $\mathcal{U}$ & $\mathcal{U}_\sigma$) | `Karpenkov.Strata.theorem_1_1_part2`, `isStratum_connectedComponentIn_U`, `isStratum_eq_connectedComponentIn_U` | [`Karpenkov/Strata.lean`](Karpenkov/Strata.lean#L407-L434), [`Karpenkov/Strata.lean`](Karpenkov/Strata.lean#L2857-L2875) |
| Local $C^\omega$ 19-manifold graph charts on $\mathcal{U}$ | `Karpenkov.Strata.U_locus_locally_smooth_graph_19` | [`Karpenkov/Strata.lean`](Karpenkov/Strata.lean#L660-L739) |
| Unconditional $\operatorname{codim} \ge 2$ on $\{F=0\}\setminus \mathcal{U}$, density, dim-20 strata | `exists_elim_poly_of_bad_locus_all`, `bad_locus_no_graph_19`, `dense_U_locus_in_smoothF`, `unstressed_stratum_isOpen` | [`Karpenkov/Strata.lean`](Karpenkov/Strata.lean#L1296-L1410) |
| Boolean strong-equation test for $\mathcal{U}$ (Section 5.3) | `Karpenkov.Strata.mem_U_locus_iff_boolean_strongEq`, `no_frame_not_mem_U_locus` | [`Karpenkov/Strata.lean`](Karpenkov/Strata.lean#L2100-L2522) |
| **Remark 5.4** (non-closedness by dilation and in $\texttt{GPLocus}\cap\operatorname{Smooth}(F=0)$) | `U_locus_not_closed_by_dilation`, `U_locus_not_relClosed_in_GP_smooth` | [`Karpenkov/Strata.lean`](Karpenkov/Strata.lean#L2554-L2840) |

---

## Repository Structure

| File | Lines | Purpose |
|---|---:|---|
| [`Karpenkov.lean`](Karpenkov.lean) | 173 | Top-level import and master theorem `Karpenkov.theorem_1_1` |
| [`Karpenkov/Graph.lean`](Karpenkov/Graph.lean) | 411 | Graph $G$, degree partition, non-Hamiltonicity, 5-cycle, combinatorial bounds for Lemma 4.1 |
| [`Karpenkov/MatrixCert.lean`](Karpenkov/MatrixCert.lean) | 465 | Kernel-checked PLU determinant verifier over $\mathbb{Z}$ and $\mathbb{F}_{1000003}$ (no `native_decide`) |
| [`Karpenkov/CertData1.lean`](Karpenkov/CertData1.lean) | 690 | Exact certificates for Table 1 ($P^\square$, $D = -295822016$), Table 3 (anchor collinearity witnesses), and Section A.2 |
| [`Karpenkov/CertData2.lean`](Karpenkov/CertData2.lean) | 2,113 | Exact certificates for Table 2 (conic determinants and mixed minors $\bmod\,1000003$), $P(19)$, $P(20)$, cube ranks, and 658 general-position triples |
| [`Karpenkov/CertData4.lean`](Karpenkov/CertData4.lean) | 1,261 | Exact certificates for $P(20)$ non-parallelizability (102 resultant determinants) and Remark 3.2 derivatives |
| [`Karpenkov/Rigidity.lean`](Karpenkov/Rigidity.lean) | 2,773 | Rigidity matrix $R(P)$, tie-down identity, pure condition $F$ and $F^h$, $GL_3$-covariance |
| [`Karpenkov/StrongEquations.lean`](Karpenkov/StrongEquations.lean) | 2,248 | Strong geometric expressions, Lemma 2.1, von Staudt arithmetic, 2730-chart system, Lemma 4.1, Theorem 1.1(1) |
| [`Karpenkov/Counterexample.lean`](Karpenkov/Counterexample.lean) | 2,745 | General position (`InGeneralPosition → HasDistinctVertices`), non-parallelizability, rational family $P(m)$, Theorem 1.1(3), Remarks 3.1 & 3.2 |
| [`Karpenkov/Irreducibility.lean`](Karpenkov/Irreducibility.lean) | 2,490 | Lemma 5.1: absolute irreducibility of $F^h$ and $F$ over any characteristic-zero field |
| [`Karpenkov/Smoothness.lean`](Karpenkov/Smoothness.lean) | 2,192 | Locus $\mathcal{U}$, Eq. (5.1) Gram adjugate, Jacobi differential, Lemma 5.2, Lemma 5.3 |
| [`Karpenkov/Strata.lean`](Karpenkov/Strata.lean) | 2,877 | Sign classes $\mathcal{U}_\sigma$, strata classification, $C^\omega$ 19-manifold charts, unconditional codimension-$\ge 2$ elimination, Boolean test, Remark 5.4, Theorem 1.1(2) |
| [`scripts/gen_certs.py`](scripts/gen_certs.py) | 569 | Standalone standard-library Python script used to generate the PLU certificates checked by Lean |

---

## Building and Checking Locally

Requires [`elan`](https://github.com/leanprover/elan) (which automatically fetches the toolchain pinned in [`lean-toolchain`](lean-toolchain): `leanprover/lean4:v4.34.0`).

```bash
# Fetch prebuilt Mathlib oleans (recommended)
lake exe cache get

# Build the entire formalization
lake build
```

Verify axioms and absence of escape hatches:

```bash
# Print axioms of the master theorem
lake env lean --stdin <<'EOF'
import Karpenkov
#print axioms Karpenkov.theorem_1_1
EOF
# Expected output:
# 'Karpenkov.theorem_1_1' depends on axioms: [propext, Classical.choice, Quot.sound]

# Confirm zero sorry / axiom / native_decide / admit in executable code
rg -n '\b(sorry|axiom|native_decide|admit|unsafe|implemented_by|extern|partial)\b' Karpenkov/ Karpenkov.lean
```
