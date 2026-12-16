import Consequences
set_option pp.proofs false
#print Gaps.A
#print Gaps.U
#print Gaps.E₀
#print Gaps.f
#print Gaps.word
#print Gaps.outer
#print Gaps.B₀
#print Gaps.L
#print Gaps.J
#print Gaps.Stable
#print Gaps.Pass
#print Gaps.Good
#print Gaps.Locks
#print Gaps.pattern
#print Gaps.scale
#print Gaps.C91
#print Gaps.P
#print Gaps.Joint
#print Gaps.Family
#print Gaps.N
#print Gaps.letters
#print Gaps.row
#print Gaps.system
#print Gaps.Solution
#print Gaps.count
#print Gaps.prob
#print Gaps.δ
#print Gaps.K729
#print Gaps.Statement
#print Gaps.Ambient

-- Field729
#check Gaps.three_zero
#print axioms Gaps.three_zero
#check Gaps.two_ne_zero
#print axioms Gaps.two_ne_zero
#check Gaps.cube
#print axioms Gaps.cube
#check Gaps.bar_add
#print axioms Gaps.bar_add
#check Gaps.norm364
#print axioms Gaps.norm364
#check Gaps.common_nonsquare
#print axioms Gaps.common_nonsquare
#check Gaps.prime_iff
#print axioms Gaps.prime_iff
#check Gaps.eq6
#print axioms Gaps.eq6

-- Orbit
#check Gaps.outer_eval
#print axioms Gaps.outer_eval
#check Gaps.orbit_identity
#print axioms Gaps.orbit_identity

-- Outer
#check Gaps.orbit_dvd
#print axioms Gaps.orbit_dvd
#check Gaps.A_L
#print axioms Gaps.A_L
#check Gaps.small_image
#print axioms Gaps.small_image
#check Gaps.eq7
#print axioms Gaps.eq7

-- Reduction
#check Gaps.word_append
#print axioms Gaps.word_append
#check Gaps.bar_bar
#print axioms Gaps.bar_bar
#check Gaps.bar_f
#print axioms Gaps.bar_f
#check Gaps.f_L
#print axioms Gaps.f_L
#check Gaps.word_L
#print axioms Gaps.word_L
#check Gaps.eliminate
#print axioms Gaps.eliminate
#check Gaps.initial
#print axioms Gaps.initial
#check Gaps.eq9
#print axioms Gaps.eq9

-- Prefix
#check Gaps.pass_append
#print axioms Gaps.pass_append
#check Gaps.pass_of_all
#print axioms Gaps.pass_of_all
#check Gaps.Locks.tail
#print axioms Gaps.Locks.tail
#check Gaps.pass_subfield
#print axioms Gaps.pass_subfield
#check Gaps.six_tests
#print axioms Gaps.six_tests
#check Gaps.pattern_zero
#print axioms Gaps.pattern_zero
#check Gaps.shifted_U
#print axioms Gaps.shifted_U
#check Gaps.base_lock
#print axioms Gaps.base_lock
#check Gaps.alpha_exists
#print axioms Gaps.alpha_exists
#check Gaps.i_exists
#print axioms Gaps.i_exists

-- Patterns
#check Gaps.scale_length
#print axioms Gaps.scale_length
#check Gaps.lock_scale
#print axioms Gaps.lock_scale
#check Gaps.shifted_scale
#print axioms Gaps.shifted_scale
#check Gaps.locks49
#print axioms Gaps.locks49
#check Gaps.cover
#print axioms Gaps.cover

-- Criterion
#check Gaps.square_norm
#print axioms Gaps.square_norm
#check Gaps.sign_square
#print axioms Gaps.sign_square
#check Gaps.unit_of_comp_sq
#print axioms Gaps.unit_of_comp_sq
#check Gaps.outer_irred
#print axioms Gaps.outer_irred
#check Gaps.comp_sq_iff
#print axioms Gaps.comp_sq_iff
#check Gaps.translate_iff
#print axioms Gaps.translate_iff
#check Gaps.critical_step
#print axioms Gaps.critical_step

-- Polynomials
#check Gaps.P_degree
#print axioms Gaps.P_degree
#check Gaps.P_pos
#print axioms Gaps.P_pos
#check Gaps.P_monic
#print axioms Gaps.P_monic
#check Gaps.P_shift
#print axioms Gaps.P_shift
#check Gaps.P_eval
#print axioms Gaps.P_eval
#check Gaps.P_append
#print axioms Gaps.P_append
#check Gaps.P_taylor
#print axioms Gaps.P_taylor
#check Gaps.joint_step
#print axioms Gaps.joint_step
#check Gaps.eq4
#print axioms Gaps.eq4
#check Gaps.six_irreducible
#print axioms Gaps.six_irreducible

-- Normal
#check Gaps.P_mem
#print axioms Gaps.P_mem
#check Gaps.complete_square
#print axioms Gaps.complete_square
#check Gaps.normal
#print axioms Gaps.normal
#check Gaps.peel
#print axioms Gaps.peel
#check Gaps.P_unique
#print axioms Gaps.P_unique
#check Gaps.eq3
#print axioms Gaps.eq3
#check Gaps.denominator
#print axioms Gaps.denominator

-- Density
#check Gaps.mem_letters
#print axioms Gaps.mem_letters
#check Gaps.proper
#print axioms Gaps.proper
#check Gaps.row_bound
#print axioms Gaps.row_bound
#check Gaps.comparison
#print axioms Gaps.comparison
#check Gaps.solve
#print axioms Gaps.solve
#check Gaps.Solution.unique
#print axioms Gaps.Solution.unique
#check Gaps.Solution.lower
#print axioms Gaps.Solution.lower

-- Counting
#check Gaps.N_count
#print axioms Gaps.N_count
#check Gaps.count_step
#print axioms Gaps.count_step
#check Gaps.prob_step
#print axioms Gaps.prob_step
#check Gaps.prob_full
#print axioms Gaps.prob_full
#check Gaps.finite_error
#print axioms Gaps.finite_error
#check Gaps.ratio
#print axioms Gaps.ratio

-- Bounds
#check Gaps.degree_error
#print axioms Gaps.degree_error
#check Gaps.delta_bounds
#print axioms Gaps.delta_bounds
#check Gaps.eq1
#print axioms Gaps.eq1
#check Gaps.limiting
#print axioms Gaps.limiting
#check Gaps.eq2
#print axioms Gaps.eq2

-- Sizes
#check Gaps.mem_C91
#print axioms Gaps.mem_C91
#check Gaps.subgroup_size
#print axioms Gaps.subgroup_size
#check Gaps.in_prime
#print axioms Gaps.in_prime
#check Gaps.six
#print axioms Gaps.six

-- Main729
#check Gaps.explicit_pattern
#print axioms Gaps.explicit_pattern
#check Gaps.proposed
#print axioms Gaps.proposed
#check Gaps.size729
#print axioms Gaps.size729
#check Gaps.main729
#print axioms Gaps.main729

-- Consequences
#check Gaps.positive_iff
#print axioms Gaps.positive_iff
#check Gaps.no_all
#print axioms Gaps.no_all
#check Gaps.ambient_card
#print axioms Gaps.ambient_card
#check Gaps.thin_size
#print axioms Gaps.thin_size
#check Gaps.thin
#print axioms Gaps.thin
