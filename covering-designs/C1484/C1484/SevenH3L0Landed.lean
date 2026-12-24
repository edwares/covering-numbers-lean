module
public import C1484.SevenLanding
public import C1484.SevenH3L0Layer12

@[expose] public section
namespace C1484.Seven.Packed
set_option maxRecDepth 65535
set_option maxHeartbeats 400000000

def pathH3L0 : List Switch := []

theorem landedH3L0 : landingCheck 2 pathH3L0 bH3L0d12 = 0 := by decide +kernel

end C1484.Seven.Packed
