module
public import C1484.SevenLanding
public import C1484.SevenS3L5Layer12

@[expose] public section
namespace C1484.Seven.Packed
set_option maxRecDepth 65535
set_option maxHeartbeats 400000000

def pathS3L5 : List Switch := []

theorem landedS3L5 : landingCheck 2 pathS3L5 bS3L5d12 = 0 := by decide +kernel

end C1484.Seven.Packed
