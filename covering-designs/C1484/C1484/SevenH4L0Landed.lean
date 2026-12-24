module
public import C1484.SevenLanding
public import C1484.SevenH4L0Layer12

@[expose] public section
namespace C1484.Seven.Packed
set_option maxRecDepth 65535
set_option maxHeartbeats 400000000

def pathH4L0 : List Switch := []

theorem landedH4L0 : landingCheck 3 pathH4L0 bH4L0d12 = 0 := by decide +kernel

end C1484.Seven.Packed
