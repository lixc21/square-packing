module

public import SquarePacking.Main

/-!
# Axiom Verification (`SquarePacking.Axioms`)

Machine-checked `#guard_msgs` audit confirming that every headline theorem in
`SquarePacking` depends only on the standard Lean 4 axioms
`[propext, Classical.choice, Quot.sound]`.
-/

/-- info: 'SquarePacking.main_three_phase_theorem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SquarePacking.main_three_phase_theorem

/-- info: 'SquarePacking.main_three_phase_packing_theorem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SquarePacking.main_three_phase_packing_theorem

/-- info: 'SquarePacking.phase_I_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SquarePacking.phase_I_lower_bound

/-- info: 'SquarePacking.explicit_three_fifths_ub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SquarePacking.explicit_three_fifths_ub

/-- info: 'SquarePacking.explicit_three_fifths_ub_all_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SquarePacking.explicit_three_fifths_ub_all_real

/-- info: 'SquarePacking.minWastedArea_three_fifths_ub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SquarePacking.minWastedArea_three_fifths_ub

/-- info: 'SquarePacking.minWastedArea_three_fifths_ub_all_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SquarePacking.minWastedArea_three_fifths_ub_all_real

/-- info: 'SquarePacking.minWastedArea_three_fifths_lb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SquarePacking.minWastedArea_three_fifths_lb

/-- info: 'SquarePacking.standardDeficiency_plus_one_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SquarePacking.standardDeficiency_plus_one_ge

/-- info: 'SquarePacking.standardDeficiency_ge_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SquarePacking.standardDeficiency_ge_sub_one

/-- info: 'SquarePacking.standardDeficiency_ge_half_of_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SquarePacking.standardDeficiency_ge_half_of_pos

/-- info: 'SquarePacking.minWastedArea_half_int_three_fifths_lb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SquarePacking.minWastedArea_half_int_three_fifths_lb
