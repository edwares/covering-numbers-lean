module

public import C1484.SevenPackedData

/-! Each chunk covers consecutive left representatives and every right side. -/
@[expose] public section
namespace C1484.Seven.Packed

set_option maxRecDepth 15000
set_option maxHeartbeats 500000000

theorem job1_4 : check (rep 0) c1 12 3 = true := by decide +kernel

end C1484.Seven.Packed
