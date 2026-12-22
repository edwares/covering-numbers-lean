module
public import C1484.SevenLanding
public import C1484.SevenH5L0Layer12

@[expose] public section
namespace C1484.Seven.Packed
set_option maxRecDepth 65535
set_option maxHeartbeats 400000000

def pathH5L0 : List Switch := []

theorem landedH5L0 : landingCheck 4 pathH5L0 bH5L0d12 = 0 := by decide +kernel

end C1484.Seven.Packed
