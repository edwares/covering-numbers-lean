module
public import C1484.SevenLanding
public import C1484.SevenS7L2Layer12

@[expose] public section
namespace C1484.Seven.Packed
set_option maxRecDepth 65535
set_option maxHeartbeats 400000000

def pathS7L2 : List Switch := []

theorem landedS7L2 : landingCheck 6 pathS7L2 bS7L2d12 = 0 := by decide +kernel

end C1484.Seven.Packed
