module

public import C1484.SevenPackedData

/-! Each chunk covers consecutive left representatives and every right side. -/
@[expose] public section
namespace C1484.Seven.Packed

set_option maxRecDepth 15000
set_option maxHeartbeats 500000000

theorem job3_0 : check (rep 2) c3 0 100 = true := by decide +kernel

end C1484.Seven.Packed
