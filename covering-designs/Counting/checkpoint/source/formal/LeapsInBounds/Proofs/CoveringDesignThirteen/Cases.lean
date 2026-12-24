module
public import LeapsInBounds.Proofs.CoveringDesignThirteen.Bits

/-! Six cases for two high-degree points and one point of minimum degree. -/
@[expose] public section
namespace LeapsInBounds.Proofs.CoveringDesignThirteen
open Finset
set_option maxHeartbeats 80000000
set_option maxRecDepth 10000
set_option Elab.async false

def test (v w : ℕ) := search 75 5 (allowed 127 v &&& mask 12 w 3)
theorem t31 : test 1927 2457 = true := by decide +kernel
theorem t62 : test 191 963 = true := by decide +kernel
theorem t63 : test 191 1799 = true := by decide +kernel
theorem t51 : test 415 993 = true := by decide +kernel
theorem t52 : test 415 1699 = true := by decide +kernel
theorem t53 : test 415 3591 = true := by decide +kernel

end LeapsInBounds.Proofs.CoveringDesignThirteen
