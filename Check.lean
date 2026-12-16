import Erdos893MersenneDensity

/-! Checks that `Erdos893MersenneDensity.proof` proves `Erdos893MersenneDensity.statement` and
prints the axioms the proof depends on. -/

theorem check : Erdos893MersenneDensity.statement := Erdos893MersenneDensity.proof

#print axioms check
