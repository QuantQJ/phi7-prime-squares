import CandidateFixedAlphaUniqueness
import CandidateCompletedAssembly

/-! The main theorem, unconditional: the fixed-alpha multiplicity hypothesis of
`CandidateCompletedAssembly.powerSaving_of_fixedAlphaMultiplicity` is discharged by
`CandidateFixedAlphaUniqueness.fixedAlphaMultiplicity`. -/
namespace CandidateUnconditional

theorem candidatePowerSaving : CandidateTarget.CandidatePowerSaving :=
  CandidateCompletedAssembly.powerSaving_of_fixedAlphaMultiplicity
    CandidateFixedAlphaUniqueness.fixedAlphaMultiplicity

end CandidateUnconditional

#print axioms CandidateFixedAlphaUniqueness.fixedAlphaMultiplicity
#print axioms CandidateUnconditional.candidatePowerSaving
