module
public import C1484.SevenLanding
public import C1484.SevenS4L5Layer12

@[expose] public section
namespace C1484.Seven.Packed
set_option maxRecDepth 65535
set_option maxHeartbeats 400000000

def pathS4L5 : List Switch := []

theorem landedS4L5 : landingCheck 3 pathS4L5 bS4L5d12 = 0 := by decide +kernel

end C1484.Seven.Packed
