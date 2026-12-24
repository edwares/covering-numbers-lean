module
public import C1484.SevenLanding
public import C1484.SevenS3L6Layer12

@[expose] public section
namespace C1484.Seven.Packed
set_option maxRecDepth 65535
set_option maxHeartbeats 400000000

def pathS3L6 : List Switch := []

theorem landedS3L6 : landingCheck 2 pathS3L6 bS3L6d12 = 0 := by decide +kernel

end C1484.Seven.Packed
