import FormalMathMachine.Machine

/-!
Axiom audit of every statement proved in this companion. Run it with
`lake env lean audit/PrintAxioms.lean`. A complete proof depends only on
`propext`, `Classical.choice` and `Quot.sound`; anything else, in particular
`sorryAx`, is a failure.
-/

#print axioms Crypto.Complexity.P_subset_BPP
#print axioms Crypto.Complexity.BPP_subset_BQP
#print axioms Crypto.Complexity.polyTime_subset_polySpace
#print axioms Crypto.Complexity.P_subset_PSPACE
#print axioms Crypto.Complexity.PolyTime.onAllAnswers_subset_onTrueAnswers
#print axioms Crypto.Complexity.PolySpace.onAllAnswers_subset_onTrueAnswers
#print axioms Crypto.Complexity.exists_spelled
#print axioms Crypto.Complexity.QCirc.sum_outProb
#print axioms Crypto.Prog.space_le_cost
#print axioms Crypto.Complexity.gate_mem_unitaryGroup
#print axioms Crypto.Complexity.callCost_le_cost
#print axioms Crypto.Complexity.qubitsWithin_space
#print axioms Crypto.Complexity.uses_time_for_all
