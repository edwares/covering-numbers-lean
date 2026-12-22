module
public import C1484.SevenLanding
public import C1484.SevenS3L7Layer12

@[expose] public section
namespace C1484.Seven.Packed
set_option maxRecDepth 65535
set_option maxHeartbeats 400000000

def pathS3L7 : List Switch := []

theorem landedS3L7 : landingCheck 2 pathS3L7 bS3L7d12 = 0 := by decide +kernel

end C1484.Seven.Packed
