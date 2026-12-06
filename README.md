# Quantum Dilaton Special Series Vol. VII Capstone - Lean 4.36.0 Formal Verification Archive

Mathlib-free Lean 4.36.0 / Lake 5.0.0 (`QdVol7Core` + `QdVol7Audit`) 100% standalone formal verification archive for *Quantum Dilaton Special Series - Volume VII Capstone: Unitary Information Recovery, Double-Double Backreaction, Lean 4.36.0 Foundry Convergence, and the Topological Hodge-de Rham Bridge* (`v1.6-Quad-Ratified-Final`):

- **Preprint DOI**: https://doi.org/10.5281/zenodo.24857493
- **Companion Software DOI**: https://doi.org/10.5281/zenodo.24882514
- **Archive Role**: 100% standalone Lean 4.36.0 verification repository (zero Mathlib and zero cross-volume dependencies).
- **Kernel Audit**: 95 / 95 audited `QuantumDilatonVol7` theorems (`KERNEL_ONLY`, 0 `sorry`, 0 `SAT_LRAT_CERT`, 0 `native_decide`).

## Modules

- **`QdVol7Core.CrossVolumeCapstoneAndQuadParity`** (`IVV-QD7-01..04`, Quad-Parity): `foundry_482_ledger_and_36_gates_exact`, `knuth_twosum_algebraic_identity`, `dekker_twoprod_algebraic_identity`, `d106_bits_preserved_at_rho125`, `d106_conditioning_and_conformal_exp_bounds` (`e^6 in (403.4, 403.5)`, `e^12 < 1.63e5`, `kappa * 2^-106 < 1.233e-17`), `vol1_surface_code_dmin_61_exact`, `vol1_carlen_lieb_dpi_and_tanh_bounds`, `vols2_to_4_cross_invariants`, `vol4_cayley_crank_nicolson_unitary_all`, `vol5_rst_reg_jacobian_det_ge_one`, `vol5_dgsem_p4_sbp_energy_and_gll_quadrature`, `vol5_and_pnt_87sr_geodesy_margins` (`10.91 um << 3.521 mm`), `vol5_conformal_lapse_positive_vs_bm_certified`, `vols_1_to_6_mirzakhani_bec_softwall_anchors`, `sylvester_2x2_spd_all`, `nath_and_siegel_h2_minors_and_lambda_min`, `sav_337_and_12_house_cycle_vanishes`, and Taylor-certified `nath_kozai_lidov_d106_certified`.
- **`QdVol7Core.DecHodgeAndReggeWhitney`** (`HODGE-SERIES-01..03`, `IVV-QD7-05`): `dec_torus_euler_zero_all_n`, `dec_torus_d1_d0_zero_all_n` (`d1 d0 = 0` for all `n`), `hodge_star_primal_dual_involution`, `dec_torus_dirichlet_energy_nonneg_all_n`, `dec_torus_ker_d0_constant_all_n` (`ker d0 = span(1_V)` for all `n`), `dec_torus_exact_periods_zero_all_n`, `dec_torus_z1_z2_closed_all_n`, `dec_torus_h1_generators_non_exact_all_n` (`dim H^1(T^2(n)) >= 2` for all `n > 0`), `dec_torus_exact_coexact_orthogonal_all_n`, `regge_closed_2manifold_euler_identity` (`2V - F = 2*(V - E + F)`), `whitney_affine_stokes_all_triangles_3d`, and `hodge_series_01_to_03_bounds`.
- **`QdVol7Core.SymplecticSp4ZAndYangMills`** (`HODGE-SERIES-04..06`, `IVV-QD7-06`): Full `Sp(4,Z)` left & right duality (`U4_symplectic`, `L4_symplectic`, `U4_symplectic_dual`, `L4_symplectic_dual`, `sp4_mul_closed`, `sp4_mul_closed_dual`, `sp4_exact_left_inverse`, `sp4_exact_right_inverse`, `sp4_principal_polarization_equations`, `sp4_shear_family_all_s`, `sp4_concrete_s12_s14_inv_exact` up to `s = 10^14`, `kappa_2 > 10^48`), inductive Hard Lefschetz Betti palindrome `choose_symm` and `hard_lefschetz_j_sigma2_betti` (`[1,4,6,4,1]`), `so3_cross_jacobi_all`, `kahler_hodge_diamonds_and_k3_signature` (`chi(K3) = 24`, `sigma(K3) = -16`), 4D `SU(2)` Yang-Mills `*4` duality (`yang_mills_star4_projectors_and_bogomolnyi_all`, `yang_mills_bogomolnyi_topological_inequality`, `yang_mills_eigenbasis_all`, `pnt_star4_basis_isomorphism_all`), and Taylor-certified Fenichel bounds (`yang_mills_fenichel_and_bps_certified`, `yang_mills_fenichel_t28_excess_floor`).
- **`QdVol7Audit`** (`qd_vol7_audit`): Lake executable classifying all `QuantumDilatonVol7` theorems dynamically via `Lean.collectAxioms` into `generated/proof-manifest.json`.

## Formal Scope (Strict Scope Boundary)

- **Proven in Mathlib-Free Lean 4.36.0 (`KERNEL_ONLY`)**: Cross-series `D_106` arithmetic identities (`TwoSum`, `TwoProd`), Taylor-certified exponential/trigonometric/logarithmic margins (`e`, `e^6`, `e^12`, `87Sr` geodesy, Kozai-Lidov `C_KL`, Fenichel contraction at `t = 3.0 s` and `2.8 s`), arbitrary-`n` torus DEC exactness (`d1 d0 = 0`), constant kernel `ker d0`, non-exact cohomology generators `z1, z2`, exact-coexact orthogonality, Regge `2V - F = 2*chi`, 3D Whitney affine Stokes, parametric `Sp(4,Z)` duality/inversion/polarization, all-`n,k` Betti symmetry, `so(3)` Jacobi identity, `K3` signature, and 4D Yang-Mills `*4` projector algebra & Bogomolnyi inequality.
- **Outside Lean Scope (Verified Classically & Numerically)**: Continuous `D_106` PDE time-stepping, continuous TEBD/RG/Lindblad/YM ODE integration, continuous Regge spherical trigonometry, and full `L^2` spectral completeness (`verify_vol7_capstone.py` and Companion Software DOI `10.5281/zenodo.24882514`).
- **OPSEC / IP Governance**: Public CC-BY-4.0 formal verification artifacts only; proprietary production applets and internal scripts remain excluded.

## Build & Verify

    lake build && lake exe qd_vol7_audit

Verify checksums prior to GitHub push or Zenodo upload:

    sha256sum -c SHA256SUMS
# QD-Special-Vol7-Lean-Verification-Final
