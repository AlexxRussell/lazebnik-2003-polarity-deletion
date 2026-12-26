import Lazebnik

namespace RefereeIndependentCheck

theorem frozen_target_binding : ∀ n : ℕ, 2 ≤ n →
    SimpleGraph.extremalNumber (n ^ 2 + n) (SimpleGraph.cycleGraph 4)
    ≤ n * (n + 1)^2 / 2 - n :=
  Deletion.lazebnik_upper

end RefereeIndependentCheck

#print axioms RefereeIndependentCheck.frozen_target_binding
