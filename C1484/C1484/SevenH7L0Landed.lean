module
public import C1484.SevenLanding
public import C1484.SevenH7L0Layer12

@[expose] public section
namespace C1484.Seven.Packed
set_option maxRecDepth 65535
set_option maxHeartbeats 400000000

def pathH7L0 : List Switch := []

theorem landedH7L0 : landingCheck 6 pathH7L0 bH7L0d12 = 0 := by decide +kernel

end C1484.Seven.Packed
