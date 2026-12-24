module
public import C1484.SevenLanding
public import C1484.SevenS5L3Layer12

@[expose] public section
namespace C1484.Seven.Packed
set_option maxRecDepth 65535
set_option maxHeartbeats 400000000

def pathS5L3 : List Switch := []

theorem landedS5L3 : landingCheck 4 pathS5L3 bS5L3d12 = 0 := by decide +kernel

end C1484.Seven.Packed
