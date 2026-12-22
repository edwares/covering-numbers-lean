module
public import C1484.SevenLanding
public import C1484.SevenH4L3Layer12

@[expose] public section
namespace C1484.Seven.Packed
set_option maxRecDepth 65535
set_option maxHeartbeats 400000000

def pathH4L3 : List Switch := []

theorem landedH4L3 : landingCheck 3 pathH4L3 bH4L3d12 = 0 := by decide +kernel

end C1484.Seven.Packed
