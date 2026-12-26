import OMAStatements.S_mo_106501
open OMA.S_mo_106501
-- Credit: @Polymath45
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3abcae46976a5e0b4d91ca7bfbe47e00a9ec260b/proofs/mo-106501.lean
theorem OMA.solution : type_of% @OMA.S_mo_106501.main := fun ⟨s, p, q⟩ => by
  have h := p ![0, 1]
  have h' := q ![0, 1] ![0, 1]
  simp [funext_iff, Fin.forall_fin_succ, fibreCup, cup, restrict, ← Matrix.zero_empty] at h h'
  grind
