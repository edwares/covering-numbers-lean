module
public import C1484.SevenLanding
public import C1484.SevenS2L8Layer12

@[expose] public section
namespace C1484.Seven.Packed
set_option maxRecDepth 65535
set_option maxHeartbeats 400000000

def pathS2L8 : List Switch := []

theorem landedS2L8 : landingCheck 1 pathS2L8 bS2L8d12 = 0 := by decide +kernel

end C1484.Seven.Packed
