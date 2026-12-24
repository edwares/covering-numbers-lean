module

public import C1484.SevenPackedData

/-! Each chunk covers consecutive left representatives and every right side. -/
@[expose] public section
namespace C1484.Seven.Packed

set_option maxRecDepth 15000
set_option maxHeartbeats 500000000

theorem job6_0 : check (rep 5) c6 0 2 = true := by decide +kernel

end C1484.Seven.Packed
