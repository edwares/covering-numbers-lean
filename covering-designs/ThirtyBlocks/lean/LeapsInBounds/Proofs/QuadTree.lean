module
public import LeapsInBounds.Proofs.QuadRows
public import LeapsInBounds.Proofs.QuadOrbit
@[expose] public section
namespace LeapsInBounds.Proofs.QuadTable
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
def edges602 : List Edge := []
theorem orbit602 : orbit row602.ts edges602 = true := by decide +kernel
theorem good602 : Good row602.ts := close _ _ valid602 orbit602 (True.intro)
def edges601 : List Edge := [⟨97,⟨1,2,4,8,16,32,64⟩,row602.ts⟩]
theorem orbit601 : orbit row601.ts edges601 = true := by decide +kernel
theorem good601 : Good row601.ts := close _ _ valid601 orbit601 (And.intro good602 (True.intro))
def edges597 : List Edge := []
theorem orbit597 : orbit row597.ts edges597 = true := by decide +kernel
theorem good597 : Good row597.ts := close _ _ valid597 orbit597 (True.intro)
def edges598 : List Edge := []
theorem orbit598 : orbit row598.ts edges598 = true := by decide +kernel
theorem good598 : Good row598.ts := close _ _ valid598 orbit598 (True.intro)
def edges599 : List Edge := [⟨81,⟨1,2,4,8,16,32,64⟩,row601.ts⟩,⟨97,⟨1,2,4,8,32,16,64⟩,row601.ts⟩]
theorem orbit599 : orbit row599.ts edges599 = true := by decide +kernel
theorem good599 : Good row599.ts := close _ _ valid599 orbit599 (And.intro good601 (And.intro good601 (True.intro)))
def edges600 : List Edge := [⟨49,⟨1,2,4,16,32,8,64⟩,row601.ts⟩,⟨73,⟨1,2,4,8,64,16,32⟩,row601.ts⟩]
theorem orbit600 : orbit row600.ts edges600 = true := by decide +kernel
theorem good600 : Good row600.ts := close _ _ valid600 orbit600 (And.intro good601 (And.intro good601 (True.intro)))
def edges587 : List Edge := []
theorem orbit587 : orbit row587.ts edges587 = true := by decide +kernel
theorem good587 : Good row587.ts := close _ _ valid587 orbit587 (True.intro)
def edges588 : List Edge := [⟨70,⟨1,2,4,8,16,32,64⟩,row597.ts⟩]
theorem orbit588 : orbit row588.ts edges588 = true := by decide +kernel
theorem good588 : Good row588.ts := close _ _ valid588 orbit588 (And.intro good597 (True.intro))
def edges589 : List Edge := [⟨73,⟨1,2,4,8,16,32,64⟩,row598.ts⟩]
theorem orbit589 : orbit row589.ts edges589 = true := by decide +kernel
theorem good589 : Good row589.ts := close _ _ valid589 orbit589 (And.intro good598 (True.intro))
def edges590 : List Edge := [⟨73,⟨1,2,4,8,16,32,64⟩,row599.ts⟩,⟨81,⟨1,2,4,16,8,32,64⟩,row599.ts⟩,⟨97,⟨1,2,4,32,8,16,64⟩,row599.ts⟩]
theorem orbit590 : orbit row590.ts edges590 = true := by decide +kernel
theorem good590 : Good row590.ts := close _ _ valid590 orbit590 (And.intro good599 (And.intro good599 (And.intro good599 (True.intro))))
def edges591 : List Edge := [⟨14,⟨1,2,4,8,16,32,64⟩,row598.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row599.ts⟩,⟨81,⟨1,2,4,8,16,64,32⟩,row599.ts⟩,⟨97,⟨1,2,4,8,32,64,16⟩,row599.ts⟩]
theorem orbit591 : orbit row591.ts edges591 = true := by decide +kernel
theorem good591 : Good row591.ts := close _ _ valid591 orbit591 (And.intro good598 (And.intro good599 (And.intro good599 (And.intro good599 (True.intro)))))
def edges592 : List Edge := [⟨49,⟨1,2,4,16,8,32,64⟩,row599.ts⟩,⟨73,⟨1,2,4,8,16,64,32⟩,row599.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row600.ts⟩]
theorem orbit592 : orbit row592.ts edges592 = true := by decide +kernel
theorem good592 : Good row592.ts := close _ _ valid592 orbit592 (And.intro good599 (And.intro good599 (And.intro good600 (True.intro))))
def edges593 : List Edge := [⟨49,⟨1,2,16,32,4,8,64⟩,row599.ts⟩,⟨69,⟨1,2,4,8,16,32,64⟩,row600.ts⟩,⟨73,⟨1,2,8,4,16,32,64⟩,row600.ts⟩]
theorem orbit593 : orbit row593.ts edges593 = true := by decide +kernel
theorem good593 : Good row593.ts := close _ _ valid593 orbit593 (And.intro good599 (And.intro good600 (And.intro good600 (True.intro))))
def edges594 : List Edge := [⟨25,⟨1,2,8,16,4,32,64⟩,row598.ts⟩]
theorem orbit594 : orbit row594.ts edges594 = true := by decide +kernel
theorem good594 : Good row594.ts := close _ _ valid594 orbit594 (And.intro good598 (True.intro))
def edges595 : List Edge := [⟨25,⟨1,8,16,2,4,32,64⟩,row600.ts⟩,⟨37,⟨1,4,32,2,8,16,64⟩,row600.ts⟩,⟨67,⟨1,2,64,4,8,16,32⟩,row600.ts⟩]
theorem orbit595 : orbit row595.ts edges595 = true := by decide +kernel
theorem good595 : Good row595.ts := close _ _ valid595 orbit595 (And.intro good600 (And.intro good600 (And.intro good600 (True.intro))))
def edges596 : List Edge := [⟨14,⟨2,4,8,1,16,32,64⟩,row597.ts⟩]
theorem orbit596 : orbit row596.ts edges596 = true := by decide +kernel
theorem good596 : Good row596.ts := close _ _ valid596 orbit596 (And.intro good597 (True.intro))
def edges562 : List Edge := []
theorem orbit562 : orbit row562.ts edges562 = true := by decide +kernel
theorem good562 : Good row562.ts := close _ _ valid562 orbit562 (True.intro)
def edges563 : List Edge := [⟨69,⟨1,2,4,8,16,32,64⟩,row587.ts⟩]
theorem orbit563 : orbit row563.ts edges563 = true := by decide +kernel
theorem good563 : Good row563.ts := close _ _ valid563 orbit563 (And.intro good587 (True.intro))
def edges564 : List Edge := [⟨69,⟨1,2,4,8,16,32,64⟩,row588.ts⟩,⟨70,⟨2,1,4,8,16,32,64⟩,row588.ts⟩]
theorem orbit564 : orbit row564.ts edges564 = true := by decide +kernel
theorem good564 : Good row564.ts := close _ _ valid564 orbit564 (And.intro good588 (And.intro good588 (True.intro)))
def edges565 : List Edge := [⟨25,⟨1,2,4,8,16,32,64⟩,row587.ts⟩,⟨38,⟨1,2,4,8,16,32,64⟩,row588.ts⟩,⟨70,⟨1,2,4,8,16,64,32⟩,row588.ts⟩]
theorem orbit565 : orbit row565.ts edges565 = true := by decide +kernel
theorem good565 : Good row565.ts := close _ _ valid565 orbit565 (And.intro good587 (And.intro good588 (And.intro good588 (True.intro))))
def edges566 : List Edge := [⟨38,⟨2,1,4,8,16,32,64⟩,row588.ts⟩,⟨69,⟨1,2,4,8,16,64,32⟩,row588.ts⟩]
theorem orbit566 : orbit row566.ts edges566 = true := by decide +kernel
theorem good566 : Good row566.ts := close _ _ valid566 orbit566 (And.intro good588 (And.intro good588 (True.intro)))
def edges567 : List Edge := [⟨69,⟨1,2,4,8,16,32,64⟩,row589.ts⟩,⟨73,⟨1,2,8,4,16,32,64⟩,row589.ts⟩]
theorem orbit567 : orbit row567.ts edges567 = true := by decide +kernel
theorem good567 : Good row567.ts := close _ _ valid567 orbit567 (And.intro good589 (And.intro good589 (True.intro)))
def edges568 : List Edge := [⟨22,⟨1,2,4,8,16,32,64⟩,row587.ts⟩,⟨41,⟨1,2,4,8,16,32,64⟩,row589.ts⟩,⟨73,⟨1,2,4,8,16,64,32⟩,row589.ts⟩]
theorem orbit568 : orbit row568.ts edges568 = true := by decide +kernel
theorem good568 : Good row568.ts := close _ _ valid568 orbit568 (And.intro good587 (And.intro good589 (And.intro good589 (True.intro))))
def edges569 : List Edge := [⟨41,⟨1,2,8,4,16,32,64⟩,row589.ts⟩,⟨69,⟨1,2,4,8,16,64,32⟩,row589.ts⟩]
theorem orbit569 : orbit row569.ts edges569 = true := by decide +kernel
theorem good569 : Good row569.ts := close _ _ valid569 orbit569 (And.intro good589 (And.intro good589 (True.intro)))
def edges570 : List Edge := []
theorem orbit570 : orbit row570.ts edges570 = true := by decide +kernel
theorem good570 : Good row570.ts := close _ _ valid570 orbit570 (True.intro)
def edges571 : List Edge := [⟨22,⟨2,1,4,8,16,32,64⟩,row587.ts⟩]
theorem orbit571 : orbit row571.ts edges571 = true := by decide +kernel
theorem good571 : Good row571.ts := close _ _ valid571 orbit571 (And.intro good587 (True.intro))
def edges572 : List Edge := [⟨69,⟨1,2,4,8,16,32,64⟩,row590.ts⟩,⟨73,⟨1,2,8,4,16,32,64⟩,row590.ts⟩,⟨81,⟨1,2,16,4,8,32,64⟩,row590.ts⟩,⟨97,⟨1,2,32,4,8,16,64⟩,row590.ts⟩]
theorem orbit572 : orbit row572.ts edges572 = true := by decide +kernel
theorem good572 : Good row572.ts := close _ _ valid572 orbit572 (And.intro good590 (And.intro good590 (And.intro good590 (And.intro good590 (True.intro)))))
def edges573 : List Edge := [⟨14,⟨1,2,4,8,16,32,64⟩,row589.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row590.ts⟩,⟨73,⟨1,2,4,8,16,32,64⟩,row591.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row592.ts⟩,⟨97,⟨1,2,4,8,32,16,64⟩,row592.ts⟩]
theorem orbit573 : orbit row573.ts edges573 = true := by decide +kernel
theorem good573 : Good row573.ts := close _ _ valid573 orbit573 (And.intro good589 (And.intro good590 (And.intro good591 (And.intro good592 (And.intro good592 (True.intro))))))
def edges574 : List Edge := [⟨49,⟨1,2,16,4,8,32,64⟩,row590.ts⟩,⟨69,⟨1,2,4,8,16,32,64⟩,row592.ts⟩,⟨73,⟨1,2,8,4,16,32,64⟩,row592.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row593.ts⟩]
theorem orbit574 : orbit row574.ts edges574 = true := by decide +kernel
theorem good574 : Good row574.ts := close _ _ valid574 orbit574 (And.intro good590 (And.intro good592 (And.intro good592 (And.intro good593 (True.intro)))))
def edges575 : List Edge := [⟨49,⟨1,16,32,2,4,8,64⟩,row590.ts⟩,⟨67,⟨1,2,4,8,16,32,64⟩,row593.ts⟩,⟨69,⟨1,4,2,8,16,32,64⟩,row593.ts⟩,⟨73,⟨1,8,2,4,16,32,64⟩,row593.ts⟩]
theorem orbit575 : orbit row575.ts edges575 = true := by decide +kernel
theorem good575 : Good row575.ts := close _ _ valid575 orbit575 (And.intro good590 (And.intro good593 (And.intro good593 (And.intro good593 (True.intro)))))
def edges576 : List Edge := [⟨41,⟨1,2,4,8,32,16,64⟩,row592.ts⟩,⟨49,⟨1,2,4,16,32,8,64⟩,row592.ts⟩,⟨73,⟨1,2,4,8,64,16,32⟩,row592.ts⟩,⟨81,⟨1,2,4,16,64,8,32⟩,row592.ts⟩]
theorem orbit576 : orbit row576.ts edges576 = true := by decide +kernel
theorem good576 : Good row576.ts := close _ _ valid576 orbit576 (And.intro good592 (And.intro good592 (And.intro good592 (And.intro good592 (True.intro)))))
def edges577 : List Edge := [⟨41,⟨1,2,8,4,32,16,64⟩,row592.ts⟩,⟨49,⟨1,2,4,16,8,32,64⟩,row593.ts⟩,⟨69,⟨1,2,4,8,64,16,32⟩,row592.ts⟩,⟨81,⟨1,2,8,16,4,64,32⟩,row593.ts⟩]
theorem orbit577 : orbit row577.ts edges577 = true := by decide +kernel
theorem good577 : Good row577.ts := close _ _ valid577 orbit577 (And.intro good592 (And.intro good593 (And.intro good592 (And.intro good593 (True.intro)))))
def edges578 : List Edge := [⟨41,⟨1,8,2,4,16,32,64⟩,row593.ts⟩,⟨49,⟨1,16,2,4,8,32,64⟩,row593.ts⟩,⟨67,⟨1,2,8,16,4,64,32⟩,row593.ts⟩,⟨69,⟨1,4,8,16,2,64,32⟩,row593.ts⟩]
theorem orbit578 : orbit row578.ts edges578 = true := by decide +kernel
theorem good578 : Good row578.ts := close _ _ valid578 orbit578 (And.intro good593 (And.intro good593 (And.intro good593 (And.intro good593 (True.intro)))))
def edges579 : List Edge := [⟨25,⟨1,8,16,2,4,32,64⟩,row587.ts⟩]
theorem orbit579 : orbit row579.ts edges579 = true := by decide +kernel
theorem good579 : Good row579.ts := close _ _ valid579 orbit579 (And.intro good587 (True.intro))
def edges580 : List Edge := []
theorem orbit580 : orbit row580.ts edges580 = true := by decide +kernel
theorem good580 : Good row580.ts := close _ _ valid580 orbit580 (True.intro)
def edges581 : List Edge := [⟨25,⟨1,2,8,16,4,32,64⟩,row589.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row594.ts⟩]
theorem orbit581 : orbit row581.ts edges581 = true := by decide +kernel
theorem good581 : Good row581.ts := close _ _ valid581 orbit581 (And.intro good589 (And.intro good594 (True.intro)))
def edges582 : List Edge := [⟨25,⟨1,8,16,2,4,32,64⟩,row589.ts⟩,⟨67,⟨1,2,4,8,16,32,64⟩,row594.ts⟩]
theorem orbit582 : orbit row582.ts edges582 = true := by decide +kernel
theorem good582 : Good row582.ts := close _ _ valid582 orbit582 (And.intro good589 (And.intro good594 (True.intro)))
def edges583 : List Edge := [⟨25,⟨1,2,8,16,4,64,32⟩,row593.ts⟩,⟨41,⟨1,2,8,32,4,64,16⟩,row593.ts⟩,⟨49,⟨1,2,16,32,4,64,8⟩,row593.ts⟩,⟨69,⟨1,2,4,64,8,16,32⟩,row591.ts⟩,⟨70,⟨1,2,8,4,64,16,32⟩,row594.ts⟩]
theorem orbit583 : orbit row583.ts edges583 = true := by decide +kernel
theorem good583 : Good row583.ts := close _ _ valid583 orbit583 (And.intro good593 (And.intro good593 (And.intro good593 (And.intro good591 (And.intro good594 (True.intro))))))
def edges584 : List Edge := [⟨67,⟨1,2,8,4,64,16,32⟩,row594.ts⟩,⟨69,⟨1,4,8,2,64,16,32⟩,row594.ts⟩]
theorem orbit584 : orbit row584.ts edges584 = true := by decide +kernel
theorem good584 : Good row584.ts := close _ _ valid584 orbit584 (And.intro good594 (And.intro good594 (True.intro)))
def edges585 : List Edge := [⟨25,⟨1,8,16,2,4,32,64⟩,row592.ts⟩,⟨37,⟨1,4,2,32,8,16,64⟩,row593.ts⟩,⟨67,⟨1,2,4,64,8,16,32⟩,row593.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row595.ts⟩]
theorem orbit585 : orbit row585.ts edges585 = true := by decide +kernel
theorem good585 : Good row585.ts := close _ _ valid585 orbit585 (And.intro good592 (And.intro good593 (And.intro good593 (And.intro good595 (True.intro)))))
def edges586 : List Edge := [⟨14,⟨2,4,8,1,16,32,64⟩,row588.ts⟩,⟨76,⟨1,2,4,8,16,32,64⟩,row596.ts⟩]
theorem orbit586 : orbit row586.ts edges586 = true := by decide +kernel
theorem good586 : Good row586.ts := close _ _ valid586 orbit586 (And.intro good588 (And.intro good596 (True.intro)))
def edges499 : List Edge := []
theorem orbit499 : orbit row499.ts edges499 = true := by decide +kernel
theorem good499 : Good row499.ts := close _ _ valid499 orbit499 (True.intro)
def edges500 : List Edge := [⟨67,⟨1,2,4,8,16,32,64⟩,row562.ts⟩]
theorem orbit500 : orbit row500.ts edges500 = true := by decide +kernel
theorem good500 : Good row500.ts := close _ _ valid500 orbit500 (And.intro good562 (True.intro))
def edges501 : List Edge := [⟨67,⟨1,2,4,8,16,32,64⟩,row563.ts⟩,⟨69,⟨1,4,2,8,16,32,64⟩,row563.ts⟩]
theorem orbit501 : orbit row501.ts edges501 = true := by decide +kernel
theorem good501 : Good row501.ts := close _ _ valid501 orbit501 (And.intro good563 (And.intro good563 (True.intro)))
def edges502 : List Edge := [⟨26,⟨1,2,4,8,16,32,64⟩,row562.ts⟩,⟨37,⟨1,2,4,8,16,32,64⟩,row563.ts⟩,⟨69,⟨1,2,4,8,16,64,32⟩,row563.ts⟩]
theorem orbit502 : orbit row502.ts edges502 = true := by decide +kernel
theorem good502 : Good row502.ts := close _ _ valid502 orbit502 (And.intro good562 (And.intro good563 (And.intro good563 (True.intro))))
def edges503 : List Edge := [⟨37,⟨1,4,2,8,16,32,64⟩,row563.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row563.ts⟩]
theorem orbit503 : orbit row503.ts edges503 = true := by decide +kernel
theorem good503 : Good row503.ts := close _ _ valid503 orbit503 (And.intro good563 (And.intro good563 (True.intro)))
def edges504 : List Edge := [⟨67,⟨1,2,4,8,16,32,64⟩,row564.ts⟩,⟨69,⟨1,4,2,8,16,32,64⟩,row564.ts⟩,⟨70,⟨2,4,1,8,16,32,64⟩,row564.ts⟩]
theorem orbit504 : orbit row504.ts edges504 = true := by decide +kernel
theorem good504 : Good row504.ts := close _ _ valid504 orbit504 (And.intro good564 (And.intro good564 (And.intro good564 (True.intro))))
def edges505 : List Edge := [⟨25,⟨1,2,4,8,16,32,64⟩,row563.ts⟩,⟨38,⟨1,2,4,8,16,32,64⟩,row564.ts⟩,⟨69,⟨1,2,4,8,16,32,64⟩,row565.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row566.ts⟩]
theorem orbit505 : orbit row505.ts edges505 = true := by decide +kernel
theorem good505 : Good row505.ts := close _ _ valid505 orbit505 (And.intro good563 (And.intro good564 (And.intro good565 (And.intro good566 (True.intro)))))
def edges506 : List Edge := [⟨38,⟨2,4,1,8,16,32,64⟩,row564.ts⟩,⟨67,⟨1,2,4,8,16,32,64⟩,row566.ts⟩,⟨69,⟨1,4,2,8,16,32,64⟩,row566.ts⟩]
theorem orbit506 : orbit row506.ts edges506 = true := by decide +kernel
theorem good506 : Good row506.ts := close _ _ valid506 orbit506 (And.intro good564 (And.intro good566 (And.intro good566 (True.intro))))
def edges507 : List Edge := [⟨67,⟨1,2,4,8,16,32,64⟩,row567.ts⟩,⟨69,⟨1,4,2,8,16,32,64⟩,row567.ts⟩,⟨73,⟨1,8,2,4,16,32,64⟩,row567.ts⟩]
theorem orbit507 : orbit row507.ts edges507 = true := by decide +kernel
theorem good507 : Good row507.ts := close _ _ valid507 orbit507 (And.intro good567 (And.intro good567 (And.intro good567 (True.intro))))
def edges508 : List Edge := [⟨22,⟨1,2,4,8,16,32,64⟩,row563.ts⟩,⟨41,⟨1,2,4,8,16,32,64⟩,row567.ts⟩,⟨69,⟨1,2,4,8,16,32,64⟩,row568.ts⟩,⟨73,⟨1,2,4,8,16,32,64⟩,row569.ts⟩]
theorem orbit508 : orbit row508.ts edges508 = true := by decide +kernel
theorem good508 : Good row508.ts := close _ _ valid508 orbit508 (And.intro good563 (And.intro good567 (And.intro good568 (And.intro good569 (True.intro)))))
def edges509 : List Edge := [⟨41,⟨1,8,2,4,16,32,64⟩,row567.ts⟩,⟨67,⟨1,2,4,8,16,32,64⟩,row569.ts⟩,⟨69,⟨1,4,2,8,16,32,64⟩,row569.ts⟩]
theorem orbit509 : orbit row509.ts edges509 = true := by decide +kernel
theorem good509 : Good row509.ts := close _ _ valid509 orbit509 (And.intro good567 (And.intro good569 (And.intro good569 (True.intro))))
def edges510 : List Edge := []
theorem orbit510 : orbit row510.ts edges510 = true := by decide +kernel
theorem good510 : Good row510.ts := close _ _ valid510 orbit510 (True.intro)
def edges511 : List Edge := [⟨22,⟨2,4,1,8,16,32,64⟩,row562.ts⟩]
theorem orbit511 : orbit row511.ts edges511 = true := by decide +kernel
theorem good511 : Good row511.ts := close _ _ valid511 orbit511 (And.intro good562 (True.intro))
def edges512 : List Edge := [⟨67,⟨1,2,4,8,16,32,64⟩,row570.ts⟩]
theorem orbit512 : orbit row512.ts edges512 = true := by decide +kernel
theorem good512 : Good row512.ts := close _ _ valid512 orbit512 (And.intro good570 (True.intro))
def edges513 : List Edge := [⟨22,⟨2,1,4,8,16,32,64⟩,row563.ts⟩,⟨41,⟨1,2,4,8,16,32,64⟩,row570.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row571.ts⟩]
theorem orbit513 : orbit row513.ts edges513 = true := by decide +kernel
theorem good513 : Good row513.ts := close _ _ valid513 orbit513 (And.intro good563 (And.intro good570 (And.intro good571 (True.intro))))
def edges514 : List Edge := [⟨22,⟨2,4,1,8,16,32,64⟩,row563.ts⟩,⟨67,⟨1,2,4,8,16,32,64⟩,row571.ts⟩]
theorem orbit514 : orbit row514.ts edges514 = true := by decide +kernel
theorem good514 : Good row514.ts := close _ _ valid514 orbit514 (And.intro good563 (And.intro good571 (True.intro)))
def edges515 : List Edge := [⟨67,⟨1,2,4,8,16,64,32⟩,row570.ts⟩]
theorem orbit515 : orbit row515.ts edges515 = true := by decide +kernel
theorem good515 : Good row515.ts := close _ _ valid515 orbit515 (And.intro good570 (True.intro))
def edges516 : List Edge := [⟨22,⟨1,2,4,8,16,32,64⟩,row565.ts⟩,⟨25,⟨1,2,4,8,16,32,64⟩,row568.ts⟩,⟨38,⟨1,2,4,8,32,16,64⟩,row565.ts⟩,⟨41,⟨1,2,4,8,32,16,64⟩,row568.ts⟩,⟨70,⟨1,2,4,8,64,16,32⟩,row565.ts⟩,⟨73,⟨1,2,4,8,64,16,32⟩,row568.ts⟩]
theorem orbit516 : orbit row516.ts edges516 = true := by decide +kernel
theorem good516 : Good row516.ts := close _ _ valid516 orbit516 (And.intro good565 (And.intro good568 (And.intro good565 (And.intro good568 (And.intro good565 (And.intro good568 (True.intro)))))))
def edges517 : List Edge := [⟨22,⟨1,2,4,8,16,32,64⟩,row566.ts⟩,⟨38,⟨1,2,4,8,32,16,64⟩,row566.ts⟩,⟨69,⟨1,2,4,8,64,16,32⟩,row565.ts⟩,⟨73,⟨2,1,4,8,64,16,32⟩,row571.ts⟩]
theorem orbit517 : orbit row517.ts edges517 = true := by decide +kernel
theorem good517 : Good row517.ts := close _ _ valid517 orbit517 (And.intro good566 (And.intro good566 (And.intro good565 (And.intro good571 (True.intro)))))
def edges518 : List Edge := [⟨25,⟨1,2,4,8,16,32,64⟩,row569.ts⟩,⟨41,⟨1,2,4,8,32,16,64⟩,row569.ts⟩,⟨69,⟨1,2,4,8,64,16,32⟩,row568.ts⟩,⟨70,⟨2,1,4,8,64,16,32⟩,row571.ts⟩]
theorem orbit518 : orbit row518.ts edges518 = true := by decide +kernel
theorem good518 : Good row518.ts := close _ _ valid518 orbit518 (And.intro good569 (And.intro good569 (And.intro good568 (And.intro good571 (True.intro)))))
def edges519 : List Edge := [⟨67,⟨2,1,4,8,64,16,32⟩,row571.ts⟩,⟨69,⟨4,1,2,8,64,16,32⟩,row571.ts⟩]
theorem orbit519 : orbit row519.ts edges519 = true := by decide +kernel
theorem good519 : Good row519.ts := close _ _ valid519 orbit519 (And.intro good571 (And.intro good571 (True.intro)))
def edges520 : List Edge := [⟨22,⟨2,4,1,8,16,32,64⟩,row566.ts⟩,⟨37,⟨1,4,2,8,32,16,64⟩,row566.ts⟩,⟨67,⟨1,2,4,8,64,16,32⟩,row566.ts⟩]
theorem orbit520 : orbit row520.ts edges520 = true := by decide +kernel
theorem good520 : Good row520.ts := close _ _ valid520 orbit520 (And.intro good566 (And.intro good566 (And.intro good566 (True.intro))))
def edges521 : List Edge := [⟨25,⟨1,8,2,4,16,32,64⟩,row569.ts⟩,⟨37,⟨1,4,2,8,32,16,64⟩,row569.ts⟩,⟨67,⟨1,2,4,8,64,16,32⟩,row569.ts⟩]
theorem orbit521 : orbit row521.ts edges521 = true := by decide +kernel
theorem good521 : Good row521.ts := close _ _ valid521 orbit521 (And.intro good569 (And.intro good569 (And.intro good569 (True.intro))))
def edges522 : List Edge := []
theorem orbit522 : orbit row522.ts edges522 = true := by decide +kernel
theorem good522 : Good row522.ts := close _ _ valid522 orbit522 (True.intro)
def edges523 : List Edge := [⟨67,⟨1,2,4,8,16,32,64⟩,row572.ts⟩,⟨69,⟨1,4,2,8,16,32,64⟩,row572.ts⟩,⟨73,⟨1,8,2,4,16,32,64⟩,row572.ts⟩,⟨81,⟨1,16,2,4,8,32,64⟩,row572.ts⟩,⟨97,⟨1,32,2,4,8,16,64⟩,row572.ts⟩]
theorem orbit523 : orbit row523.ts edges523 = true := by decide +kernel
theorem good523 : Good row523.ts := close _ _ valid523 orbit523 (And.intro good572 (And.intro good572 (And.intro good572 (And.intro good572 (And.intro good572 (True.intro))))))
def edges524 : List Edge := [⟨14,⟨1,2,4,8,16,32,64⟩,row567.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row572.ts⟩,⟨69,⟨1,2,4,8,16,32,64⟩,row573.ts⟩,⟨73,⟨1,2,8,4,16,32,64⟩,row573.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row574.ts⟩,⟨97,⟨1,2,4,8,32,16,64⟩,row574.ts⟩]
theorem orbit524 : orbit row524.ts edges524 = true := by decide +kernel
theorem good524 : Good row524.ts := close _ _ valid524 orbit524 (And.intro good567 (And.intro good572 (And.intro good573 (And.intro good573 (And.intro good574 (And.intro good574 (True.intro)))))))
def edges525 : List Edge := [⟨49,⟨1,16,2,4,8,32,64⟩,row572.ts⟩,⟨67,⟨1,2,4,8,16,32,64⟩,row574.ts⟩,⟨69,⟨1,4,2,8,16,32,64⟩,row574.ts⟩,⟨73,⟨1,8,2,4,16,32,64⟩,row574.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row575.ts⟩]
theorem orbit525 : orbit row525.ts edges525 = true := by decide +kernel
theorem good525 : Good row525.ts := close _ _ valid525 orbit525 (And.intro good572 (And.intro good574 (And.intro good574 (And.intro good574 (And.intro good575 (True.intro))))))
def edges526 : List Edge := [⟨14,⟨1,2,4,8,16,32,64⟩,row568.ts⟩,⟨22,⟨1,2,4,16,8,32,64⟩,row568.ts⟩,⟨41,⟨1,2,4,8,16,32,64⟩,row573.ts⟩,⟨49,⟨1,2,4,16,8,32,64⟩,row573.ts⟩,⟨73,⟨1,2,4,8,16,64,32⟩,row573.ts⟩,⟨81,⟨1,2,4,16,8,64,32⟩,row573.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row576.ts⟩]
theorem orbit526 : orbit row526.ts edges526 = true := by decide +kernel
theorem good526 : Good row526.ts := close _ _ valid526 orbit526 (And.intro good568 (And.intro good568 (And.intro good573 (And.intro good573 (And.intro good573 (And.intro good573 (And.intro good576 (True.intro))))))))
def edges527 : List Edge := [⟨14,⟨1,2,4,8,16,32,64⟩,row569.ts⟩,⟨41,⟨1,2,8,4,16,32,64⟩,row573.ts⟩,⟨49,⟨1,2,4,16,8,32,64⟩,row574.ts⟩,⟨69,⟨1,2,4,8,16,64,32⟩,row573.ts⟩,⟨81,⟨1,2,8,16,4,64,32⟩,row574.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row577.ts⟩]
theorem orbit527 : orbit row527.ts edges527 = true := by decide +kernel
theorem good527 : Good row527.ts := close _ _ valid527 orbit527 (And.intro good569 (And.intro good573 (And.intro good574 (And.intro good573 (And.intro good574 (And.intro good577 (True.intro)))))))
def edges528 : List Edge := [⟨41,⟨1,2,4,8,32,16,64⟩,row574.ts⟩,⟨49,⟨1,2,4,16,32,8,64⟩,row574.ts⟩,⟨69,⟨1,2,4,8,16,32,64⟩,row576.ts⟩,⟨73,⟨1,2,4,8,16,32,64⟩,row577.ts⟩,⟨81,⟨1,2,4,16,8,32,64⟩,row577.ts⟩]
theorem orbit528 : orbit row528.ts edges528 = true := by decide +kernel
theorem good528 : Good row528.ts := close _ _ valid528 orbit528 (And.intro good574 (And.intro good574 (And.intro good576 (And.intro good577 (And.intro good577 (True.intro))))))
def edges529 : List Edge := [⟨41,⟨1,8,2,4,16,32,64⟩,row574.ts⟩,⟨49,⟨1,16,2,4,8,32,64⟩,row574.ts⟩,⟨67,⟨1,2,8,16,4,64,32⟩,row574.ts⟩,⟨69,⟨1,4,8,16,2,64,32⟩,row574.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row578.ts⟩]
theorem orbit529 : orbit row529.ts edges529 = true := by decide +kernel
theorem good529 : Good row529.ts := close _ _ valid529 orbit529 (And.intro good574 (And.intro good574 (And.intro good574 (And.intro good574 (And.intro good578 (True.intro))))))
def edges530 : List Edge := [⟨41,⟨1,8,2,4,32,16,64⟩,row574.ts⟩,⟨49,⟨1,2,4,16,8,32,64⟩,row575.ts⟩,⟨67,⟨1,2,4,8,16,32,64⟩,row577.ts⟩,⟨69,⟨1,4,2,8,16,32,64⟩,row577.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row578.ts⟩]
theorem orbit530 : orbit row530.ts edges530 = true := by decide +kernel
theorem good530 : Good row530.ts := close _ _ valid530 orbit530 (And.intro good574 (And.intro good575 (And.intro good577 (And.intro good577 (And.intro good578 (True.intro))))))
def edges531 : List Edge := []
theorem orbit531 : orbit row531.ts edges531 = true := by decide +kernel
theorem good531 : Good row531.ts := close _ _ valid531 orbit531 (True.intro)
def edges532 : List Edge := [⟨25,⟨1,8,16,2,4,32,64⟩,row563.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row579.ts⟩]
theorem orbit532 : orbit row532.ts edges532 = true := by decide +kernel
theorem good532 : Good row532.ts := close _ _ valid532 orbit532 (And.intro good563 (And.intro good579 (True.intro)))
def edges533 : List Edge := [⟨67,⟨1,2,4,8,16,32,64⟩,row580.ts⟩]
theorem orbit533 : orbit row533.ts edges533 = true := by decide +kernel
theorem good533 : Good row533.ts := close _ _ valid533 orbit533 (And.intro good580 (True.intro))
def edges534 : List Edge := [⟨14,⟨1,2,4,8,16,32,64⟩,row570.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row580.ts⟩]
theorem orbit534 : orbit row534.ts edges534 = true := by decide +kernel
theorem good534 : Good row534.ts := close _ _ valid534 orbit534 (And.intro good570 (And.intro good580 (True.intro)))
def edges535 : List Edge := [⟨14,⟨1,2,4,8,16,32,64⟩,row571.ts⟩,⟨22,⟨1,2,4,16,8,32,64⟩,row571.ts⟩]
theorem orbit535 : orbit row535.ts edges535 = true := by decide +kernel
theorem good535 : Good row535.ts := close _ _ valid535 orbit535 (And.intro good571 (And.intro good571 (True.intro)))
def edges536 : List Edge := [⟨25,⟨1,2,8,16,4,32,64⟩,row567.ts⟩,⟨38,⟨1,2,4,8,16,32,64⟩,row580.ts⟩,⟨73,⟨1,2,4,8,16,32,64⟩,row581.ts⟩,⟨81,⟨1,2,4,16,8,32,64⟩,row581.ts⟩]
theorem orbit536 : orbit row536.ts edges536 = true := by decide +kernel
theorem good536 : Good row536.ts := close _ _ valid536 orbit536 (And.intro good567 (And.intro good580 (And.intro good581 (And.intro good581 (True.intro)))))
def edges537 : List Edge := [⟨25,⟨1,8,2,16,4,32,64⟩,row567.ts⟩,⟨67,⟨1,2,4,8,16,32,64⟩,row581.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row582.ts⟩]
theorem orbit537 : orbit row537.ts edges537 = true := by decide +kernel
theorem good537 : Good row537.ts := close _ _ valid537 orbit537 (And.intro good567 (And.intro good581 (And.intro good582 (True.intro))))
def edges538 : List Edge := [⟨14,⟨2,1,8,4,16,32,64⟩,row571.ts⟩,⟨25,⟨1,2,8,16,4,32,64⟩,row568.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row581.ts⟩,⟨81,⟨1,2,4,8,16,64,32⟩,row581.ts⟩]
theorem orbit538 : orbit row538.ts edges538 = true := by decide +kernel
theorem good538 : Good row538.ts := close _ _ valid538 orbit538 (And.intro good571 (And.intro good568 (And.intro good581 (And.intro good581 (True.intro)))))
def edges539 : List Edge := [⟨25,⟨1,2,8,16,4,32,64⟩,row569.ts⟩,⟨49,⟨1,2,4,16,8,32,64⟩,row581.ts⟩,⟨73,⟨1,2,4,8,16,64,32⟩,row581.ts⟩]
theorem orbit539 : orbit row539.ts edges539 = true := by decide +kernel
theorem good539 : Good row539.ts := close _ _ valid539 orbit539 (And.intro good569 (And.intro good581 (And.intro good581 (True.intro))))
def edges540 : List Edge := [⟨25,⟨1,8,2,16,4,32,64⟩,row569.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row582.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row581.ts⟩]
theorem orbit540 : orbit row540.ts edges540 = true := by decide +kernel
theorem good540 : Good row540.ts := close _ _ valid540 orbit540 (And.intro good569 (And.intro good582 (And.intro good581 (True.intro))))
def edges541 : List Edge := [⟨67,⟨1,2,4,8,16,64,32⟩,row580.ts⟩]
theorem orbit541 : orbit row541.ts edges541 = true := by decide +kernel
theorem good541 : Good row541.ts := close _ _ valid541 orbit541 (And.intro good580 (True.intro))
def edges542 : List Edge := [⟨25,⟨1,8,16,2,4,32,64⟩,row568.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row579.ts⟩,⟨35,⟨1,2,4,8,16,32,64⟩,row582.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row582.ts⟩]
theorem orbit542 : orbit row542.ts edges542 = true := by decide +kernel
theorem good542 : Good row542.ts := close _ _ valid542 orbit542 (And.intro good568 (And.intro good579 (And.intro good582 (And.intro good582 (True.intro)))))
def edges543 : List Edge := [⟨25,⟨1,2,8,16,4,64,32⟩,row574.ts⟩,⟨41,⟨1,2,4,8,32,16,64⟩,row577.ts⟩,⟨49,⟨1,2,4,16,32,8,64⟩,row577.ts⟩,⟨69,⟨1,2,4,64,8,16,32⟩,row573.ts⟩,⟨70,⟨1,2,8,4,64,16,32⟩,row581.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row583.ts⟩]
theorem orbit543 : orbit row543.ts edges543 = true := by decide +kernel
theorem good543 : Good row543.ts := close _ _ valid543 orbit543 (And.intro good574 (And.intro good577 (And.intro good577 (And.intro good573 (And.intro good581 (And.intro good583 (True.intro)))))))
def edges544 : List Edge := [⟨67,⟨1,2,8,4,64,16,32⟩,row581.ts⟩,⟨69,⟨1,4,8,2,64,16,32⟩,row581.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row584.ts⟩]
theorem orbit544 : orbit row544.ts edges544 = true := by decide +kernel
theorem good544 : Good row544.ts := close _ _ valid544 orbit544 (And.intro good581 (And.intro good581 (And.intro good584 (True.intro))))
def edges545 : List Edge := [⟨25,⟨1,2,4,8,16,32,64⟩,row578.ts⟩,⟨41,⟨1,2,4,8,32,16,64⟩,row578.ts⟩,⟨49,⟨1,2,4,16,32,8,64⟩,row578.ts⟩,⟨67,⟨1,2,4,8,16,32,64⟩,row583.ts⟩,⟨69,⟨1,4,2,8,16,32,64⟩,row583.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row584.ts⟩]
theorem orbit545 : orbit row545.ts edges545 = true := by decide +kernel
theorem good545 : Good row545.ts := close _ _ valid545 orbit545 (And.intro good578 (And.intro good578 (And.intro good578 (And.intro good583 (And.intro good583 (And.intro good584 (True.intro)))))))
def edges546 : List Edge := [⟨37,⟨4,1,2,32,64,8,16⟩,row571.ts⟩,⟨67,⟨2,1,4,64,32,8,16⟩,row571.ts⟩]
theorem orbit546 : orbit row546.ts edges546 = true := by decide +kernel
theorem good546 : Good row546.ts := close _ _ valid546 orbit546 (And.intro good571 (And.intro good571 (True.intro)))
def edges547 : List Edge := [⟨25,⟨1,8,2,16,4,32,64⟩,row574.ts⟩,⟨37,⟨1,4,2,32,8,16,64⟩,row574.ts⟩,⟨67,⟨1,2,4,8,64,16,32⟩,row577.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row585.ts⟩,⟨97,⟨1,2,8,4,32,16,64⟩,row585.ts⟩]
theorem orbit547 : orbit row547.ts edges547 = true := by decide +kernel
theorem good547 : Good row547.ts := close _ _ valid547 orbit547 (And.intro good574 (And.intro good574 (And.intro good577 (And.intro good585 (And.intro good585 (True.intro))))))
def edges548 : List Edge := [⟨25,⟨1,2,8,16,4,32,64⟩,row575.ts⟩,⟨37,⟨1,4,32,2,8,16,64⟩,row573.ts⟩,⟨38,⟨1,2,8,4,32,16,64⟩,row582.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row583.ts⟩,⟨73,⟨1,2,8,4,32,16,64⟩,row585.ts⟩,⟨81,⟨1,2,16,4,32,8,64⟩,row585.ts⟩]
theorem orbit548 : orbit row548.ts edges548 = true := by decide +kernel
theorem good548 : Good row548.ts := close _ _ valid548 orbit548 (And.intro good575 (And.intro good573 (And.intro good582 (And.intro good583 (And.intro good585 (And.intro good585 (True.intro)))))))
def edges549 : List Edge := [⟨25,⟨1,2,8,16,4,32,64⟩,row577.ts⟩,⟨37,⟨1,2,4,32,8,16,64⟩,row577.ts⟩,⟨49,⟨1,2,16,32,64,4,8⟩,row577.ts⟩,⟨69,⟨1,2,4,64,16,8,32⟩,row577.ts⟩,⟨73,⟨1,2,8,64,32,4,16⟩,row577.ts⟩]
theorem orbit549 : orbit row549.ts edges549 = true := by decide +kernel
theorem good549 : Good row549.ts := close _ _ valid549 orbit549 (And.intro good577 (And.intro good577 (And.intro good577 (And.intro good577 (And.intro good577 (True.intro))))))
def edges550 : List Edge := [⟨25,⟨1,2,8,4,16,32,64⟩,row578.ts⟩,⟨37,⟨1,4,2,32,8,16,64⟩,row577.ts⟩,⟨49,⟨1,2,16,4,32,8,64⟩,row585.ts⟩,⟨67,⟨1,2,4,64,16,8,32⟩,row577.ts⟩,⟨73,⟨1,4,8,2,64,16,32⟩,row585.ts⟩]
theorem orbit550 : orbit row550.ts edges550 = true := by decide +kernel
theorem good550 : Good row550.ts := close _ _ valid550 orbit550 (And.intro good578 (And.intro good577 (And.intro good585 (And.intro good577 (And.intro good585 (True.intro))))))
def edges551 : List Edge := [⟨37,⟨1,2,4,8,16,32,64⟩,row584.ts⟩,⟨67,⟨1,2,8,64,4,16,32⟩,row581.ts⟩,⟨69,⟨1,4,8,2,64,16,32⟩,row582.ts⟩]
theorem orbit551 : orbit row551.ts edges551 = true := by decide +kernel
theorem good551 : Good row551.ts := close _ _ valid551 orbit551 (And.intro good584 (And.intro good581 (And.intro good582 (True.intro))))
def edges552 : List Edge := [⟨25,⟨1,8,16,2,4,32,64⟩,row576.ts⟩,⟨35,⟨1,2,32,8,16,4,64⟩,row585.ts⟩,⟨37,⟨1,4,32,8,16,2,64⟩,row585.ts⟩,⟨67,⟨1,2,64,8,16,4,32⟩,row585.ts⟩,⟨69,⟨1,4,64,8,16,2,32⟩,row585.ts⟩]
theorem orbit552 : orbit row552.ts edges552 = true := by decide +kernel
theorem good552 : Good row552.ts := close _ _ valid552 orbit552 (And.intro good576 (And.intro good585 (And.intro good585 (And.intro good585 (And.intro good585 (True.intro))))))
def edges553 : List Edge := []
theorem orbit553 : orbit row553.ts edges553 = true := by decide +kernel
theorem good553 : Good row553.ts := close _ _ valid553 orbit553 (True.intro)
def edges554 : List Edge := [⟨14,⟨2,4,1,8,16,32,64⟩,row570.ts⟩]
theorem orbit554 : orbit row554.ts edges554 = true := by decide +kernel
theorem good554 : Good row554.ts := close _ _ valid554 orbit554 (And.intro good570 (True.intro))
def edges555 : List Edge := [⟨21,⟨4,1,16,2,8,32,64⟩,row571.ts⟩,⟨25,⟨1,2,8,4,16,32,64⟩,row579.ts⟩]
theorem orbit555 : orbit row555.ts edges555 = true := by decide +kernel
theorem good555 : Good row555.ts := close _ _ valid555 orbit555 (And.intro good571 (And.intro good579 (True.intro)))
def edges556 : List Edge := []
theorem orbit556 : orbit row556.ts edges556 = true := by decide +kernel
theorem good556 : Good row556.ts := close _ _ valid556 orbit556 (True.intro)
def edges557 : List Edge := [⟨14,⟨2,4,8,1,16,32,64⟩,row564.ts⟩,⟨74,⟨1,2,4,8,16,32,64⟩,row586.ts⟩,⟨76,⟨1,4,2,8,16,32,64⟩,row586.ts⟩]
theorem orbit557 : orbit row557.ts edges557 = true := by decide +kernel
theorem good557 : Good row557.ts := close _ _ valid557 orbit557 (And.intro good564 (And.intro good586 (And.intro good586 (True.intro))))
def edges558 : List Edge := [⟨14,⟨2,4,8,1,16,32,64⟩,row565.ts⟩,⟨19,⟨2,1,16,4,8,32,64⟩,row579.ts⟩,⟨44,⟨1,2,4,8,16,32,64⟩,row586.ts⟩,⟨76,⟨1,2,4,8,16,64,32⟩,row586.ts⟩]
theorem orbit558 : orbit row558.ts edges558 = true := by decide +kernel
theorem good558 : Good row558.ts := close _ _ valid558 orbit558 (And.intro good565 (And.intro good579 (And.intro good586 (And.intro good586 (True.intro)))))
def edges559 : List Edge := [⟨14,⟨2,4,8,1,16,32,64⟩,row566.ts⟩,⟨44,⟨1,4,2,8,16,32,64⟩,row586.ts⟩,⟨74,⟨1,2,4,8,16,64,32⟩,row586.ts⟩]
theorem orbit559 : orbit row559.ts edges559 = true := by decide +kernel
theorem good559 : Good row559.ts := close _ _ valid559 orbit559 (And.intro good566 (And.intro good586 (And.intro good586 (True.intro))))
def edges560 : List Edge := [⟨13,⟨1,4,8,2,32,64,16⟩,row584.ts⟩,⟨21,⟨1,4,16,2,32,64,8⟩,row584.ts⟩,⟨25,⟨1,8,16,2,32,64,4⟩,row584.ts⟩]
theorem orbit560 : orbit row560.ts edges560 = true := by decide +kernel
theorem good560 : Good row560.ts := close _ _ valid560 orbit560 (And.intro good584 (And.intro good584 (And.intro good584 (True.intro))))
def edges561 : List Edge := []
theorem orbit561 : orbit row561.ts edges561 = true := by decide +kernel
theorem good561 : Good row561.ts := close _ _ valid561 orbit561 (True.intro)
def edges401 : List Edge := [⟨28,⟨1,2,4,8,16,32,64⟩,row499.ts⟩,⟨35,⟨1,2,4,8,16,32,64⟩,row500.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row500.ts⟩]
theorem orbit401 : orbit row401.ts edges401 = true := by decide +kernel
theorem good401 : Good row401.ts := close _ _ valid401 orbit401 (And.intro good499 (And.intro good500 (And.intro good500 (True.intro))))
def edges402 : List Edge := [⟨26,⟨1,2,4,8,16,32,64⟩,row500.ts⟩,⟨37,⟨1,2,4,8,16,32,64⟩,row501.ts⟩,⟨67,⟨1,2,4,8,16,32,64⟩,row502.ts⟩,⟨69,⟨1,2,4,8,16,32,64⟩,row503.ts⟩]
theorem orbit402 : orbit row402.ts edges402 = true := by decide +kernel
theorem good402 : Good row402.ts := close _ _ valid402 orbit402 (And.intro good500 (And.intro good501 (And.intro good502 (And.intro good503 (True.intro)))))
def edges403 : List Edge := [⟨25,⟨1,2,4,8,16,32,64⟩,row501.ts⟩,⟨38,⟨1,2,4,8,16,32,64⟩,row504.ts⟩,⟨67,⟨1,2,4,8,16,32,64⟩,row505.ts⟩,⟨69,⟨1,4,2,8,16,32,64⟩,row505.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row506.ts⟩]
theorem orbit403 : orbit row403.ts edges403 = true := by decide +kernel
theorem good403 : Good row403.ts := close _ _ valid403 orbit403 (And.intro good501 (And.intro good504 (And.intro good505 (And.intro good505 (And.intro good506 (True.intro))))))
def edges404 : List Edge := [⟨25,⟨1,2,4,8,16,32,64⟩,row502.ts⟩,⟨26,⟨2,1,4,8,16,32,64⟩,row502.ts⟩,⟨37,⟨1,2,4,8,16,32,64⟩,row505.ts⟩,⟨38,⟨2,1,4,8,16,32,64⟩,row505.ts⟩,⟨69,⟨1,2,4,8,16,64,32⟩,row505.ts⟩,⟨70,⟨2,1,4,8,16,64,32⟩,row505.ts⟩]
theorem orbit404 : orbit row404.ts edges404 = true := by decide +kernel
theorem good404 : Good row404.ts := close _ _ valid404 orbit404 (And.intro good502 (And.intro good502 (And.intro good505 (And.intro good505 (And.intro good505 (And.intro good505 (True.intro)))))))
def edges405 : List Edge := [⟨25,⟨1,2,4,8,16,32,64⟩,row503.ts⟩,⟨37,⟨1,4,2,8,16,32,64⟩,row505.ts⟩,⟨38,⟨2,1,4,8,16,32,64⟩,row506.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row505.ts⟩,⟨70,⟨4,1,2,8,16,64,32⟩,row506.ts⟩]
theorem orbit405 : orbit row405.ts edges405 = true := by decide +kernel
theorem good405 : Good row405.ts := close _ _ valid405 orbit405 (And.intro good503 (And.intro good505 (And.intro good506 (And.intro good505 (And.intro good506 (True.intro))))))
def edges406 : List Edge := [⟨22,⟨1,2,4,8,16,32,64⟩,row501.ts⟩,⟨41,⟨1,2,4,8,16,32,64⟩,row507.ts⟩,⟨67,⟨1,2,4,8,16,32,64⟩,row508.ts⟩,⟨69,⟨1,4,2,8,16,32,64⟩,row508.ts⟩,⟨73,⟨1,2,4,8,16,32,64⟩,row509.ts⟩]
theorem orbit406 : orbit row406.ts edges406 = true := by decide +kernel
theorem good406 : Good row406.ts := close _ _ valid406 orbit406 (And.intro good501 (And.intro good507 (And.intro good508 (And.intro good508 (And.intro good509 (True.intro))))))
def edges407 : List Edge := [⟨22,⟨1,2,4,8,16,32,64⟩,row502.ts⟩,⟨26,⟨1,2,8,4,16,32,64⟩,row502.ts⟩,⟨37,⟨1,2,4,8,16,32,64⟩,row508.ts⟩,⟨41,⟨1,2,8,4,16,32,64⟩,row508.ts⟩,⟨69,⟨1,2,4,8,16,64,32⟩,row508.ts⟩,⟨73,⟨1,2,8,4,16,64,32⟩,row508.ts⟩]
theorem orbit407 : orbit row407.ts edges407 = true := by decide +kernel
theorem good407 : Good row407.ts := close _ _ valid407 orbit407 (And.intro good502 (And.intro good502 (And.intro good508 (And.intro good508 (And.intro good508 (And.intro good508 (True.intro)))))))
def edges408 : List Edge := [⟨22,⟨1,2,4,8,16,32,64⟩,row503.ts⟩,⟨37,⟨1,4,2,8,16,32,64⟩,row508.ts⟩,⟨41,⟨1,2,8,4,16,32,64⟩,row509.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row508.ts⟩,⟨73,⟨1,4,8,2,16,64,32⟩,row509.ts⟩]
theorem orbit408 : orbit row408.ts edges408 = true := by decide +kernel
theorem good408 : Good row408.ts := close _ _ valid408 orbit408 (And.intro good503 (And.intro good508 (And.intro good509 (And.intro good508 (And.intro good509 (True.intro))))))
def edges409 : List Edge := [⟨22,⟨2,4,1,8,16,32,64⟩,row500.ts⟩,⟨41,⟨1,2,4,8,16,32,64⟩,row510.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row511.ts⟩]
theorem orbit409 : orbit row409.ts edges409 = true := by decide +kernel
theorem good409 : Good row409.ts := close _ _ valid409 orbit409 (And.intro good500 (And.intro good510 (And.intro good511 (True.intro))))
def edges410 : List Edge := [⟨22,⟨2,1,4,8,16,32,64⟩,row501.ts⟩,⟨41,⟨1,2,4,8,16,32,64⟩,row512.ts⟩,⟨67,⟨1,2,4,8,16,32,64⟩,row513.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row514.ts⟩]
theorem orbit410 : orbit row410.ts edges410 = true := by decide +kernel
theorem good410 : Good row410.ts := close _ _ valid410 orbit410 (And.intro good501 (And.intro good512 (And.intro good513 (And.intro good514 (True.intro)))))
def edges411 : List Edge := [⟨22,⟨2,1,4,8,16,32,64⟩,row502.ts⟩,⟨25,⟨1,2,8,4,16,32,64⟩,row502.ts⟩,⟨38,⟨1,2,4,8,16,32,64⟩,row513.ts⟩,⟨41,⟨2,1,8,4,16,32,64⟩,row513.ts⟩,⟨70,⟨1,2,4,8,16,64,32⟩,row513.ts⟩,⟨73,⟨2,1,8,4,16,64,32⟩,row513.ts⟩]
theorem orbit411 : orbit row411.ts edges411 = true := by decide +kernel
theorem good411 : Good row411.ts := close _ _ valid411 orbit411 (And.intro good502 (And.intro good502 (And.intro good513 (And.intro good513 (And.intro good513 (And.intro good513 (True.intro)))))))
def edges412 : List Edge := [⟨22,⟨2,1,4,8,16,32,64⟩,row503.ts⟩,⟨38,⟨1,2,4,8,16,32,64⟩,row514.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row513.ts⟩,⟨73,⟨1,2,4,8,16,32,64⟩,row515.ts⟩]
theorem orbit412 : orbit row412.ts edges412 = true := by decide +kernel
theorem good412 : Good row412.ts := close _ _ valid412 orbit412 (And.intro good503 (And.intro good514 (And.intro good513 (And.intro good515 (True.intro)))))
def edges413 : List Edge := [⟨28,⟨1,2,4,8,16,32,64⟩,row510.ts⟩,⟨35,⟨1,2,4,8,16,32,64⟩,row512.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row515.ts⟩]
theorem orbit413 : orbit row413.ts edges413 = true := by decide +kernel
theorem good413 : Good row413.ts := close _ _ valid413 orbit413 (And.intro good510 (And.intro good512 (And.intro good515 (True.intro))))
def edges414 : List Edge := [⟨22,⟨2,4,1,8,16,32,64⟩,row502.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row511.ts⟩,⟨35,⟨1,2,4,8,16,32,64⟩,row514.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row514.ts⟩]
theorem orbit414 : orbit row414.ts edges414 = true := by decide +kernel
theorem good414 : Good row414.ts := close _ _ valid414 orbit414 (And.intro good502 (And.intro good511 (And.intro good514 (And.intro good514 (True.intro)))))
def edges415 : List Edge := [⟨22,⟨1,2,4,8,16,32,64⟩,row505.ts⟩,⟨25,⟨1,2,4,8,16,32,64⟩,row508.ts⟩,⟨38,⟨1,2,4,8,32,16,64⟩,row505.ts⟩,⟨41,⟨1,2,4,8,32,16,64⟩,row508.ts⟩,⟨69,⟨1,2,4,8,16,32,64⟩,row516.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row517.ts⟩,⟨73,⟨1,2,4,8,16,32,64⟩,row518.ts⟩]
theorem orbit415 : orbit row415.ts edges415 = true := by decide +kernel
theorem good415 : Good row415.ts := close _ _ valid415 orbit415 (And.intro good505 (And.intro good508 (And.intro good505 (And.intro good508 (And.intro good516 (And.intro good517 (And.intro good518 (True.intro))))))))
def edges416 : List Edge := [⟨22,⟨1,2,4,8,16,32,64⟩,row506.ts⟩,⟨38,⟨1,2,4,8,32,16,64⟩,row506.ts⟩,⟨67,⟨1,2,4,8,16,32,64⟩,row517.ts⟩,⟨69,⟨1,4,2,8,16,32,64⟩,row517.ts⟩,⟨73,⟨1,2,4,8,16,32,64⟩,row519.ts⟩]
theorem orbit416 : orbit row416.ts edges416 = true := by decide +kernel
theorem good416 : Good row416.ts := close _ _ valid416 orbit416 (And.intro good506 (And.intro good506 (And.intro good517 (And.intro good517 (And.intro good519 (True.intro))))))
def edges417 : List Edge := [⟨25,⟨1,2,4,8,16,32,64⟩,row509.ts⟩,⟨41,⟨1,2,4,8,32,16,64⟩,row509.ts⟩,⟨67,⟨1,2,4,8,16,32,64⟩,row518.ts⟩,⟨69,⟨1,4,2,8,16,32,64⟩,row518.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row519.ts⟩]
theorem orbit417 : orbit row417.ts edges417 = true := by decide +kernel
theorem good417 : Good row417.ts := close _ _ valid417 orbit417 (And.intro good509 (And.intro good509 (And.intro good518 (And.intro good518 (And.intro good519 (True.intro))))))
def edges418 : List Edge := [⟨22,⟨2,1,4,8,16,32,64⟩,row505.ts⟩,⟨26,⟨1,2,4,8,16,32,64⟩,row513.ts⟩,⟨37,⟨1,2,4,8,32,16,64⟩,row505.ts⟩,⟨41,⟨2,1,4,8,32,16,64⟩,row513.ts⟩,⟨69,⟨1,2,4,8,16,64,32⟩,row517.ts⟩,⟨70,⟨2,1,4,8,32,64,16⟩,row517.ts⟩]
theorem orbit418 : orbit row418.ts edges418 = true := by decide +kernel
theorem good418 : Good row418.ts := close _ _ valid418 orbit418 (And.intro good505 (And.intro good513 (And.intro good505 (And.intro good513 (And.intro good517 (And.intro good517 (True.intro)))))))
def edges419 : List Edge := [⟨22,⟨2,1,4,8,16,32,64⟩,row506.ts⟩,⟨37,⟨1,4,2,8,32,16,64⟩,row505.ts⟩,⟨41,⟨2,1,4,8,32,16,64⟩,row514.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row517.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row520.ts⟩]
theorem orbit419 : orbit row419.ts edges419 = true := by decide +kernel
theorem good419 : Good row419.ts := close _ _ valid419 orbit419 (And.intro good506 (And.intro good505 (And.intro good514 (And.intro good517 (And.intro good520 (True.intro))))))
def edges420 : List Edge := [⟨25,⟨1,2,8,4,16,32,64⟩,row508.ts⟩,⟨26,⟨2,1,8,4,16,32,64⟩,row513.ts⟩,⟨37,⟨1,2,4,8,32,16,64⟩,row508.ts⟩,⟨38,⟨2,1,4,8,32,16,64⟩,row513.ts⟩,⟨69,⟨1,2,4,8,16,64,32⟩,row518.ts⟩,⟨73,⟨1,2,8,4,32,64,16⟩,row518.ts⟩]
theorem orbit420 : orbit row420.ts edges420 = true := by decide +kernel
theorem good420 : Good row420.ts := close _ _ valid420 orbit420 (And.intro good508 (And.intro good513 (And.intro good508 (And.intro good513 (And.intro good518 (And.intro good518 (True.intro)))))))
def edges421 : List Edge := [⟨25,⟨1,2,8,4,16,32,64⟩,row509.ts⟩,⟨37,⟨1,4,2,8,32,16,64⟩,row508.ts⟩,⟨38,⟨2,1,4,8,32,16,64⟩,row514.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row518.ts⟩,⟨73,⟨1,2,4,8,16,32,64⟩,row521.ts⟩]
theorem orbit421 : orbit row421.ts edges421 = true := by decide +kernel
theorem good421 : Good row421.ts := close _ _ valid421 orbit421 (And.intro good509 (And.intro good508 (And.intro good514 (And.intro good518 (And.intro good521 (True.intro))))))
def edges422 : List Edge := [⟨26,⟨1,2,4,8,16,32,64⟩,row515.ts⟩,⟨37,⟨1,2,4,8,16,32,64⟩,row519.ts⟩,⟨67,⟨2,1,4,8,64,16,32⟩,row513.ts⟩,⟨69,⟨4,1,2,8,64,16,32⟩,row514.ts⟩]
theorem orbit422 : orbit row422.ts edges422 = true := by decide +kernel
theorem good422 : Good row422.ts := close _ _ valid422 orbit422 (And.intro good515 (And.intro good519 (And.intro good513 (And.intro good514 (True.intro)))))
def edges423 : List Edge := [⟨22,⟨2,4,1,8,16,64,32⟩,row515.ts⟩,⟨38,⟨2,4,8,1,32,64,16⟩,row515.ts⟩,⟨73,⟨1,2,4,8,16,32,64⟩,row522.ts⟩]
theorem orbit423 : orbit row423.ts edges423 = true := by decide +kernel
theorem good423 : Good row423.ts := close _ _ valid423 orbit423 (And.intro good515 (And.intro good515 (And.intro good522 (True.intro))))
def edges424 : List Edge := [⟨14,⟨1,2,4,8,16,32,64⟩,row507.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row523.ts⟩,⟨67,⟨1,2,4,8,16,32,64⟩,row524.ts⟩,⟨69,⟨1,4,2,8,16,32,64⟩,row524.ts⟩,⟨73,⟨1,8,2,4,16,32,64⟩,row524.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row525.ts⟩,⟨97,⟨1,2,4,8,32,16,64⟩,row525.ts⟩]
theorem orbit424 : orbit row424.ts edges424 = true := by decide +kernel
theorem good424 : Good row424.ts := close _ _ valid424 orbit424 (And.intro good507 (And.intro good523 (And.intro good524 (And.intro good524 (And.intro good524 (And.intro good525 (And.intro good525 (True.intro))))))))
def edges425 : List Edge := [⟨14,⟨1,2,4,8,16,32,64⟩,row508.ts⟩,⟨22,⟨1,2,4,16,8,32,64⟩,row508.ts⟩,⟨41,⟨1,2,4,8,16,32,64⟩,row524.ts⟩,⟨49,⟨1,2,4,16,8,32,64⟩,row524.ts⟩,⟨69,⟨1,2,4,8,16,32,64⟩,row526.ts⟩,⟨73,⟨1,2,4,8,16,32,64⟩,row527.ts⟩,⟨81,⟨1,2,4,16,8,32,64⟩,row527.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row528.ts⟩]
theorem orbit425 : orbit row425.ts edges425 = true := by decide +kernel
theorem good425 : Good row425.ts := close _ _ valid425 orbit425 (And.intro good508 (And.intro good508 (And.intro good524 (And.intro good524 (And.intro good526 (And.intro good527 (And.intro good527 (And.intro good528 (True.intro)))))))))
def edges426 : List Edge := [⟨14,⟨1,2,4,8,16,32,64⟩,row509.ts⟩,⟨41,⟨1,8,2,4,16,32,64⟩,row524.ts⟩,⟨49,⟨1,2,4,16,8,32,64⟩,row525.ts⟩,⟨67,⟨1,2,4,8,16,32,64⟩,row527.ts⟩,⟨69,⟨1,4,2,8,16,32,64⟩,row527.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row529.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row530.ts⟩]
theorem orbit426 : orbit row426.ts edges426 = true := by decide +kernel
theorem good426 : Good row426.ts := close _ _ valid426 orbit426 (And.intro good509 (And.intro good524 (And.intro good525 (And.intro good527 (And.intro good527 (And.intro good529 (And.intro good530 (True.intro))))))))
def edges427 : List Edge := [⟨41,⟨1,2,4,8,32,16,64⟩,row525.ts⟩,⟨49,⟨1,2,4,16,32,8,64⟩,row525.ts⟩,⟨67,⟨1,2,4,8,16,32,64⟩,row528.ts⟩,⟨69,⟨1,4,2,8,16,32,64⟩,row528.ts⟩,⟨73,⟨1,2,4,8,16,32,64⟩,row530.ts⟩,⟨81,⟨1,2,4,16,8,32,64⟩,row530.ts⟩]
theorem orbit427 : orbit row427.ts edges427 = true := by decide +kernel
theorem good427 : Good row427.ts := close _ _ valid427 orbit427 (And.intro good525 (And.intro good525 (And.intro good528 (And.intro good528 (And.intro good530 (And.intro good530 (True.intro)))))))
def edges428 : List Edge := [⟨37,⟨1,2,4,8,16,32,64⟩,row528.ts⟩,⟨41,⟨1,2,8,4,16,32,64⟩,row528.ts⟩,⟨49,⟨1,2,16,4,8,32,64⟩,row528.ts⟩,⟨69,⟨1,2,4,8,16,64,32⟩,row528.ts⟩,⟨73,⟨1,2,8,4,16,64,32⟩,row528.ts⟩,⟨81,⟨1,2,16,4,8,64,32⟩,row528.ts⟩]
theorem orbit428 : orbit row428.ts edges428 = true := by decide +kernel
theorem good428 : Good row428.ts := close _ _ valid428 orbit428 (And.intro good528 (And.intro good528 (And.intro good528 (And.intro good528 (And.intro good528 (And.intro good528 (True.intro)))))))
def edges429 : List Edge := [⟨37,⟨1,4,2,8,16,32,64⟩,row528.ts⟩,⟨41,⟨1,2,8,4,16,32,64⟩,row530.ts⟩,⟨49,⟨1,2,16,4,8,32,64⟩,row530.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row528.ts⟩,⟨73,⟨1,4,8,2,16,64,32⟩,row530.ts⟩,⟨81,⟨1,4,16,2,8,64,32⟩,row530.ts⟩]
theorem orbit429 : orbit row429.ts edges429 = true := by decide +kernel
theorem good429 : Good row429.ts := close _ _ valid429 orbit429 (And.intro good528 (And.intro good530 (And.intro good530 (And.intro good528 (And.intro good530 (And.intro good530 (True.intro)))))))
def edges430 : List Edge := [⟨14,⟨1,2,4,8,16,32,64⟩,row510.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row531.ts⟩]
theorem orbit430 : orbit row430.ts edges430 = true := by decide +kernel
theorem good430 : Good row430.ts := close _ _ valid430 orbit430 (And.intro good510 (And.intro good531 (True.intro)))
def edges431 : List Edge := [⟨14,⟨1,2,4,8,16,32,64⟩,row511.ts⟩,⟨22,⟨1,2,4,16,8,32,64⟩,row511.ts⟩]
theorem orbit431 : orbit row431.ts edges431 = true := by decide +kernel
theorem good431 : Good row431.ts := close _ _ valid431 orbit431 (And.intro good511 (And.intro good511 (True.intro)))
def edges432 : List Edge := [⟨25,⟨1,8,16,2,4,32,64⟩,row501.ts⟩,⟨38,⟨1,2,4,8,16,32,64⟩,row531.ts⟩,⟨73,⟨1,2,4,8,16,32,64⟩,row532.ts⟩,⟨81,⟨1,2,4,16,8,32,64⟩,row532.ts⟩]
theorem orbit432 : orbit row432.ts edges432 = true := by decide +kernel
theorem good432 : Good row432.ts := close _ _ valid432 orbit432 (And.intro good501 (And.intro good531 (And.intro good532 (And.intro good532 (True.intro)))))
def edges433 : List Edge := [⟨14,⟨2,1,8,4,16,32,64⟩,row511.ts⟩,⟨25,⟨1,8,16,2,4,32,64⟩,row502.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row532.ts⟩,⟨81,⟨1,2,4,8,16,64,32⟩,row532.ts⟩]
theorem orbit433 : orbit row433.ts edges433 = true := by decide +kernel
theorem good433 : Good row433.ts := close _ _ valid433 orbit433 (And.intro good511 (And.intro good502 (And.intro good532 (And.intro good532 (True.intro)))))
def edges434 : List Edge := [⟨25,⟨1,8,16,2,4,32,64⟩,row503.ts⟩,⟨49,⟨1,2,4,16,8,32,64⟩,row532.ts⟩,⟨73,⟨1,2,4,8,16,64,32⟩,row532.ts⟩]
theorem orbit434 : orbit row434.ts edges434 = true := by decide +kernel
theorem good434 : Good row434.ts := close _ _ valid434 orbit434 (And.intro good503 (And.intro good532 (And.intro good532 (True.intro))))
def edges435 : List Edge := [⟨14,⟨1,2,4,8,16,32,64⟩,row512.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row533.ts⟩,⟨67,⟨1,2,4,8,16,32,64⟩,row534.ts⟩]
theorem orbit435 : orbit row435.ts edges435 = true := by decide +kernel
theorem good435 : Good row435.ts := close _ _ valid435 orbit435 (And.intro good512 (And.intro good533 (And.intro good534 (True.intro))))
def edges436 : List Edge := [⟨14,⟨1,2,4,8,16,32,64⟩,row513.ts⟩,⟨22,⟨1,2,4,16,8,32,64⟩,row513.ts⟩,⟨41,⟨1,2,4,8,16,32,64⟩,row534.ts⟩,⟨49,⟨1,2,4,16,8,32,64⟩,row534.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row535.ts⟩]
theorem orbit436 : orbit row436.ts edges436 = true := by decide +kernel
theorem good436 : Good row436.ts := close _ _ valid436 orbit436 (And.intro good513 (And.intro good513 (And.intro good534 (And.intro good534 (And.intro good535 (True.intro))))))
def edges437 : List Edge := [⟨14,⟨1,2,4,8,16,32,64⟩,row514.ts⟩,⟨22,⟨1,2,4,16,8,32,64⟩,row514.ts⟩,⟨67,⟨1,2,4,8,16,32,64⟩,row535.ts⟩]
theorem orbit437 : orbit row437.ts edges437 = true := by decide +kernel
theorem good437 : Good row437.ts := close _ _ valid437 orbit437 (And.intro good514 (And.intro good514 (And.intro good535 (True.intro))))
def edges438 : List Edge := [⟨25,⟨1,2,8,16,4,32,64⟩,row507.ts⟩,⟨38,⟨1,2,4,8,16,32,64⟩,row533.ts⟩,⟨67,⟨1,2,4,8,16,32,64⟩,row536.ts⟩,⟨73,⟨1,2,4,8,16,32,64⟩,row537.ts⟩,⟨81,⟨1,2,4,16,8,32,64⟩,row537.ts⟩]
theorem orbit438 : orbit row438.ts edges438 = true := by decide +kernel
theorem good438 : Good row438.ts := close _ _ valid438 orbit438 (And.intro good507 (And.intro good533 (And.intro good536 (And.intro good537 (And.intro good537 (True.intro))))))
def edges439 : List Edge := [⟨14,⟨2,1,8,4,16,32,64⟩,row513.ts⟩,⟨25,⟨1,2,8,16,4,32,64⟩,row508.ts⟩,⟨38,⟨1,2,4,8,16,32,64⟩,row534.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row536.ts⟩,⟨73,⟨1,2,4,8,16,32,64⟩,row538.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row539.ts⟩]
theorem orbit439 : orbit row439.ts edges439 = true := by decide +kernel
theorem good439 : Good row439.ts := close _ _ valid439 orbit439 (And.intro good513 (And.intro good508 (And.intro good534 (And.intro good536 (And.intro good538 (And.intro good539 (True.intro)))))))
def edges440 : List Edge := [⟨14,⟨2,1,8,4,16,32,64⟩,row514.ts⟩,⟨25,⟨1,8,2,16,4,32,64⟩,row508.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row537.ts⟩,⟨67,⟨1,2,4,8,16,32,64⟩,row538.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row540.ts⟩]
theorem orbit440 : orbit row440.ts edges440 = true := by decide +kernel
theorem good440 : Good row440.ts := close _ _ valid440 orbit440 (And.intro good514 (And.intro good508 (And.intro good537 (And.intro good538 (And.intro good540 (True.intro))))))
def edges441 : List Edge := [⟨25,⟨1,2,8,16,4,32,64⟩,row509.ts⟩,⟨49,⟨1,2,4,16,8,32,64⟩,row537.ts⟩,⟨67,⟨1,2,4,8,16,32,64⟩,row539.ts⟩,⟨73,⟨1,2,4,8,16,32,64⟩,row540.ts⟩]
theorem orbit441 : orbit row441.ts edges441 = true := by decide +kernel
theorem good441 : Good row441.ts := close _ _ valid441 orbit441 (And.intro good509 (And.intro good537 (And.intro good539 (And.intro good540 (True.intro)))))
def edges442 : List Edge := [⟨14,⟨1,2,4,8,16,32,64⟩,row515.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row534.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row541.ts⟩]
theorem orbit442 : orbit row442.ts edges442 = true := by decide +kernel
theorem good442 : Good row442.ts := close _ _ valid442 orbit442 (And.intro good515 (And.intro good534 (And.intro good541 (True.intro))))
def edges443 : List Edge := [⟨25,⟨1,8,16,2,4,64,32⟩,row509.ts⟩,⟨41,⟨1,2,4,8,16,32,64⟩,row540.ts⟩,⟨49,⟨1,2,4,16,8,32,64⟩,row540.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row536.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row541.ts⟩]
theorem orbit443 : orbit row443.ts edges443 = true := by decide +kernel
theorem good443 : Good row443.ts := close _ _ valid443 orbit443 (And.intro good509 (And.intro good540 (And.intro good540 (And.intro good536 (And.intro good541 (True.intro))))))
def edges444 : List Edge := [⟨28,⟨1,2,4,8,16,32,64⟩,row531.ts⟩,⟨35,⟨1,2,4,8,16,32,64⟩,row533.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row541.ts⟩]
theorem orbit444 : orbit row444.ts edges444 = true := by decide +kernel
theorem good444 : Good row444.ts := close _ _ valid444 orbit444 (And.intro good531 (And.intro good533 (And.intro good541 (True.intro))))
def edges445 : List Edge := [⟨25,⟨1,8,16,2,4,32,64⟩,row508.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row532.ts⟩,⟨35,⟨1,2,4,8,16,32,64⟩,row537.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row540.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row542.ts⟩]
theorem orbit445 : orbit row445.ts edges445 = true := by decide +kernel
theorem good445 : Good row445.ts := close _ _ valid445 orbit445 (And.intro good508 (And.intro good532 (And.intro good537 (And.intro good540 (And.intro good542 (True.intro))))))
def edges446 : List Edge := [⟨14,⟨1,2,4,8,16,32,64⟩,row516.ts⟩,⟨22,⟨1,2,4,16,8,32,64⟩,row516.ts⟩,⟨25,⟨1,2,4,8,16,32,64⟩,row526.ts⟩,⟨38,⟨1,2,4,32,8,16,64⟩,row516.ts⟩,⟨41,⟨1,2,4,8,32,16,64⟩,row526.ts⟩,⟨49,⟨1,2,4,16,32,8,64⟩,row526.ts⟩,⟨70,⟨1,2,4,64,8,16,32⟩,row516.ts⟩,⟨73,⟨1,2,4,8,64,16,32⟩,row526.ts⟩,⟨81,⟨1,2,4,16,64,8,32⟩,row526.ts⟩,⟨97,⟨1,2,4,32,64,8,16⟩,row526.ts⟩]
theorem orbit446 : orbit row446.ts edges446 = true := by decide +kernel
theorem good446 : Good row446.ts := close _ _ valid446 orbit446 (And.intro good516 (And.intro good516 (And.intro good526 (And.intro good516 (And.intro good526 (And.intro good526 (And.intro good516 (And.intro good526 (And.intro good526 (And.intro good526 (True.intro)))))))))))
def edges447 : List Edge := [⟨14,⟨1,2,4,8,16,32,64⟩,row517.ts⟩,⟨22,⟨1,2,4,16,8,32,64⟩,row517.ts⟩,⟨38,⟨1,2,4,32,8,16,64⟩,row517.ts⟩,⟨69,⟨1,2,4,64,8,16,32⟩,row516.ts⟩,⟨73,⟨1,2,8,4,64,16,32⟩,row538.ts⟩,⟨81,⟨1,2,16,4,64,8,32⟩,row538.ts⟩,⟨97,⟨1,2,32,4,64,8,16⟩,row538.ts⟩]
theorem orbit447 : orbit row447.ts edges447 = true := by decide +kernel
theorem good447 : Good row447.ts := close _ _ valid447 orbit447 (And.intro good517 (And.intro good517 (And.intro good517 (And.intro good516 (And.intro good538 (And.intro good538 (And.intro good538 (True.intro))))))))
def edges448 : List Edge := [⟨14,⟨1,2,4,8,16,32,64⟩,row518.ts⟩,⟨25,⟨1,2,4,8,16,32,64⟩,row527.ts⟩,⟨41,⟨1,2,4,8,32,16,64⟩,row527.ts⟩,⟨49,⟨1,2,4,16,32,8,64⟩,row528.ts⟩,⟨69,⟨1,2,4,8,64,16,32⟩,row526.ts⟩,⟨70,⟨1,2,8,4,64,16,32⟩,row538.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row543.ts⟩,⟨97,⟨1,2,4,8,32,16,64⟩,row543.ts⟩]
theorem orbit448 : orbit row448.ts edges448 = true := by decide +kernel
theorem good448 : Good row448.ts := close _ _ valid448 orbit448 (And.intro good518 (And.intro good527 (And.intro good527 (And.intro good528 (And.intro good526 (And.intro good538 (And.intro good543 (And.intro good543 (True.intro)))))))))
def edges449 : List Edge := [⟨14,⟨1,2,4,8,16,32,64⟩,row519.ts⟩,⟨67,⟨1,2,8,4,64,16,32⟩,row538.ts⟩,⟨69,⟨1,4,8,2,64,16,32⟩,row538.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row544.ts⟩,⟨97,⟨1,2,4,8,32,16,64⟩,row544.ts⟩]
theorem orbit449 : orbit row449.ts edges449 = true := by decide +kernel
theorem good449 : Good row449.ts := close _ _ valid449 orbit449 (And.intro good519 (And.intro good538 (And.intro good538 (And.intro good544 (And.intro good544 (True.intro))))))
def edges450 : List Edge := [⟨25,⟨1,2,4,8,16,32,64⟩,row529.ts⟩,⟨41,⟨1,2,4,8,32,16,64⟩,row530.ts⟩,⟨49,⟨1,2,4,16,32,8,64⟩,row530.ts⟩,⟨67,⟨1,2,4,8,16,32,64⟩,row543.ts⟩,⟨69,⟨1,4,2,8,16,32,64⟩,row543.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row544.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row545.ts⟩]
theorem orbit450 : orbit row450.ts edges450 = true := by decide +kernel
theorem good450 : Good row450.ts := close _ _ valid450 orbit450 (And.intro good529 (And.intro good530 (And.intro good530 (And.intro good543 (And.intro good543 (And.intro good544 (And.intro good545 (True.intro))))))))
def edges451 : List Edge := [⟨14,⟨2,1,4,8,32,64,16⟩,row517.ts⟩,⟨22,⟨2,1,4,16,32,64,8⟩,row517.ts⟩,⟨26,⟨1,2,4,8,16,32,64⟩,row535.ts⟩,⟨37,⟨1,2,4,32,8,16,64⟩,row517.ts⟩,⟨69,⟨1,2,4,64,8,16,32⟩,row517.ts⟩,⟨97,⟨2,1,4,32,64,8,16⟩,row535.ts⟩]
theorem orbit451 : orbit row451.ts edges451 = true := by decide +kernel
theorem good451 : Good row451.ts := close _ _ valid451 orbit451 (And.intro good517 (And.intro good517 (And.intro good535 (And.intro good517 (And.intro good517 (And.intro good535 (True.intro)))))))
def edges452 : List Edge := [⟨37,⟨1,2,4,32,8,16,64⟩,row518.ts⟩,⟨41,⟨1,2,8,4,32,16,64⟩,row539.ts⟩,⟨49,⟨1,2,16,4,32,8,64⟩,row539.ts⟩,⟨69,⟨1,2,64,4,32,8,16⟩,row538.ts⟩,⟨70,⟨2,1,4,32,64,8,16⟩,row535.ts⟩]
theorem orbit452 : orbit row452.ts edges452 = true := by decide +kernel
theorem good452 : Good row452.ts := close _ _ valid452 orbit452 (And.intro good518 (And.intro good539 (And.intro good539 (And.intro good538 (And.intro good535 (True.intro))))))
def edges453 : List Edge := [⟨14,⟨1,2,4,8,16,32,64⟩,row520.ts⟩,⟨22,⟨1,2,4,16,8,32,64⟩,row520.ts⟩,⟨37,⟨1,4,2,32,8,16,64⟩,row517.ts⟩,⟨67,⟨1,2,4,64,8,16,32⟩,row517.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row546.ts⟩]
theorem orbit453 : orbit row453.ts edges453 = true := by decide +kernel
theorem good453 : Good row453.ts := close _ _ valid453 orbit453 (And.intro good520 (And.intro good520 (And.intro good517 (And.intro good517 (And.intro good546 (True.intro))))))
def edges454 : List Edge := [⟨37,⟨1,4,2,32,8,16,64⟩,row518.ts⟩,⟨41,⟨1,2,8,4,32,16,64⟩,row540.ts⟩,⟨49,⟨1,2,16,4,32,8,64⟩,row540.ts⟩,⟨67,⟨1,2,64,4,32,8,16⟩,row538.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row546.ts⟩]
theorem orbit454 : orbit row454.ts edges454 = true := by decide +kernel
theorem good454 : Good row454.ts := close _ _ valid454 orbit454 (And.intro good518 (And.intro good540 (And.intro good540 (And.intro good538 (And.intro good546 (True.intro))))))
def edges455 : List Edge := [⟨37,⟨1,2,4,32,8,16,64⟩,row519.ts⟩,⟨67,⟨2,1,4,32,64,8,16⟩,row535.ts⟩,⟨69,⟨1,2,4,8,16,32,64⟩,row546.ts⟩]
theorem orbit455 : orbit row455.ts edges455 = true := by decide +kernel
theorem good455 : Good row455.ts := close _ _ valid455 orbit455 (And.intro good519 (And.intro good535 (And.intro good546 (True.intro))))
def edges456 : List Edge := [⟨25,⟨1,2,8,16,4,32,64⟩,row524.ts⟩,⟨26,⟨1,2,4,8,16,32,64⟩,row536.ts⟩,⟨37,⟨1,2,4,32,8,16,64⟩,row524.ts⟩,⟨38,⟨1,2,8,4,32,16,64⟩,row536.ts⟩,⟨69,⟨1,2,4,8,16,64,32⟩,row543.ts⟩,⟨73,⟨1,2,8,4,32,64,16⟩,row543.ts⟩,⟨81,⟨1,2,16,4,32,64,8⟩,row543.ts⟩,⟨97,⟨1,2,32,8,16,64,4⟩,row543.ts⟩]
theorem orbit456 : orbit row456.ts edges456 = true := by decide +kernel
theorem good456 : Good row456.ts := close _ _ valid456 orbit456 (And.intro good524 (And.intro good536 (And.intro good524 (And.intro good536 (And.intro good543 (And.intro good543 (And.intro good543 (And.intro good543 (True.intro)))))))))
def edges457 : List Edge := [⟨25,⟨1,2,8,16,4,32,64⟩,row525.ts⟩,⟨37,⟨1,4,2,32,8,16,64⟩,row524.ts⟩,⟨38,⟨1,2,8,4,32,16,64⟩,row537.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row543.ts⟩,⟨73,⟨1,2,4,8,16,32,64⟩,row547.ts⟩,⟨81,⟨1,2,4,16,8,32,64⟩,row547.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row548.ts⟩]
theorem orbit457 : orbit row457.ts edges457 = true := by decide +kernel
theorem good457 : Good row457.ts := close _ _ valid457 orbit457 (And.intro good525 (And.intro good524 (And.intro good537 (And.intro good543 (And.intro good547 (And.intro good547 (And.intro good548 (True.intro))))))))
def edges458 : List Edge := [⟨25,⟨1,2,8,16,4,32,64⟩,row527.ts⟩,⟨26,⟨1,2,4,8,16,32,64⟩,row539.ts⟩,⟨37,⟨1,2,4,8,32,16,64⟩,row528.ts⟩,⟨49,⟨1,2,16,4,32,64,8⟩,row543.ts⟩,⟨69,⟨1,2,4,16,64,8,32⟩,row528.ts⟩,⟨73,⟨1,2,8,4,64,32,16⟩,row543.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row549.ts⟩]
theorem orbit458 : orbit row458.ts edges458 = true := by decide +kernel
theorem good458 : Good row458.ts := close _ _ valid458 orbit458 (And.intro good527 (And.intro good539 (And.intro good528 (And.intro good543 (And.intro good528 (And.intro good543 (And.intro good549 (True.intro))))))))
def edges459 : List Edge := [⟨14,⟨1,2,4,8,16,32,64⟩,row521.ts⟩,⟨25,⟨1,8,2,4,16,32,64⟩,row527.ts⟩,⟨37,⟨1,4,2,8,32,16,64⟩,row527.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row547.ts⟩,⟨67,⟨1,2,4,8,64,16,32⟩,row527.ts⟩,⟨81,⟨1,4,2,8,16,64,32⟩,row547.ts⟩,⟨97,⟨1,8,2,4,32,64,16⟩,row547.ts⟩]
theorem orbit459 : orbit row459.ts edges459 = true := by decide +kernel
theorem good459 : Good row459.ts := close _ _ valid459 orbit459 (And.intro good521 (And.intro good527 (And.intro good527 (And.intro good547 (And.intro good527 (And.intro good547 (And.intro good547 (True.intro))))))))
def edges460 : List Edge := [⟨25,⟨1,2,8,4,16,32,64⟩,row529.ts⟩,⟨37,⟨1,4,2,8,32,16,64⟩,row528.ts⟩,⟨49,⟨1,2,4,16,8,32,64⟩,row547.ts⟩,⟨67,⟨1,2,4,16,64,8,32⟩,row528.ts⟩,⟨73,⟨1,4,2,8,16,64,32⟩,row547.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row550.ts⟩]
theorem orbit460 : orbit row460.ts edges460 = true := by decide +kernel
theorem good460 : Good row460.ts := close _ _ valid460 orbit460 (And.intro good529 (And.intro good528 (And.intro good547 (And.intro good528 (And.intro good547 (And.intro good550 (True.intro)))))))
def edges461 : List Edge := [⟨25,⟨1,2,8,4,16,32,64⟩,row530.ts⟩,⟨37,⟨1,4,2,32,8,16,64⟩,row527.ts⟩,⟨38,⟨1,2,8,4,32,16,64⟩,row540.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row548.ts⟩,⟨67,⟨1,2,4,8,64,16,32⟩,row543.ts⟩,⟨73,⟨1,8,2,4,32,64,16⟩,row547.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row550.ts⟩]
theorem orbit461 : orbit row461.ts edges461 = true := by decide +kernel
theorem good461 : Good row461.ts := close _ _ valid461 orbit461 (And.intro good530 (And.intro good527 (And.intro good540 (And.intro good548 (And.intro good543 (And.intro good547 (And.intro good550 (True.intro))))))))
def edges462 : List Edge := [⟨25,⟨1,2,8,16,4,32,64⟩,row530.ts⟩,⟨37,⟨1,2,4,32,8,16,64⟩,row530.ts⟩,⟨49,⟨1,2,16,32,4,8,64⟩,row547.ts⟩,⟨67,⟨1,2,4,8,16,32,64⟩,row549.ts⟩,⟨69,⟨1,2,4,8,16,32,64⟩,row550.ts⟩,⟨73,⟨1,2,8,4,32,16,64⟩,row550.ts⟩]
theorem orbit462 : orbit row462.ts edges462 = true := by decide +kernel
theorem good462 : Good row462.ts := close _ _ valid462 orbit462 (And.intro good530 (And.intro good530 (And.intro good547 (And.intro good549 (And.intro good550 (And.intro good550 (True.intro)))))))
def edges463 : List Edge := [⟨26,⟨1,2,4,8,16,32,64⟩,row541.ts⟩,⟨37,⟨1,2,4,8,16,32,64⟩,row544.ts⟩,⟨67,⟨1,2,8,4,64,16,32⟩,row536.ts⟩,⟨69,⟨1,4,8,2,64,16,32⟩,row537.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row551.ts⟩]
theorem orbit463 : orbit row463.ts edges463 = true := by decide +kernel
theorem good463 : Good row463.ts := close _ _ valid463 orbit463 (And.intro good541 (And.intro good544 (And.intro good536 (And.intro good537 (And.intro good551 (True.intro))))))
def edges464 : List Edge := [⟨37,⟨1,2,4,8,32,16,64⟩,row544.ts⟩,⟨67,⟨1,2,8,4,64,16,32⟩,row539.ts⟩,⟨69,⟨1,4,8,2,64,16,32⟩,row540.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row551.ts⟩]
theorem orbit464 : orbit row464.ts edges464 = true := by decide +kernel
theorem good464 : Good row464.ts := close _ _ valid464 orbit464 (And.intro good544 (And.intro good539 (And.intro good540 (And.intro good551 (True.intro)))))
def edges465 : List Edge := [⟨25,⟨1,8,16,2,4,64,32⟩,row530.ts⟩,⟨37,⟨1,2,4,8,16,32,64⟩,row545.ts⟩,⟨41,⟨1,2,8,4,32,16,64⟩,row550.ts⟩,⟨49,⟨1,2,16,4,32,8,64⟩,row550.ts⟩,⟨67,⟨1,2,64,8,16,32,4⟩,row543.ts⟩,⟨69,⟨1,4,2,8,16,64,32⟩,row548.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row551.ts⟩]
theorem orbit465 : orbit row465.ts edges465 = true := by decide +kernel
theorem good465 : Good row465.ts := close _ _ valid465 orbit465 (And.intro good530 (And.intro good545 (And.intro good550 (And.intro good550 (And.intro good543 (And.intro good548 (And.intro good551 (True.intro))))))))
def edges466 : List Edge := [⟨35,⟨1,2,8,32,4,16,64⟩,row537.ts⟩,⟨37,⟨1,4,8,32,2,16,64⟩,row537.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row551.ts⟩,⟨69,⟨1,4,2,8,16,64,32⟩,row551.ts⟩]
theorem orbit466 : orbit row466.ts edges466 = true := by decide +kernel
theorem good466 : Good row466.ts := close _ _ valid466 orbit466 (And.intro good537 (And.intro good537 (And.intro good551 (And.intro good551 (True.intro)))))
def edges467 : List Edge := [⟨25,⟨1,8,16,2,4,32,64⟩,row526.ts⟩,⟨26,⟨1,2,4,8,16,32,64⟩,row542.ts⟩,⟨28,⟨1,4,2,8,16,32,64⟩,row542.ts⟩,⟨35,⟨1,2,8,4,32,16,64⟩,row548.ts⟩,⟨37,⟨1,4,8,2,32,16,64⟩,row548.ts⟩,⟨67,⟨1,2,8,4,64,16,32⟩,row548.ts⟩,⟨69,⟨1,4,8,2,64,16,32⟩,row548.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row552.ts⟩]
theorem orbit467 : orbit row467.ts edges467 = true := by decide +kernel
theorem good467 : Good row467.ts := close _ _ valid467 orbit467 (And.intro good526 (And.intro good542 (And.intro good542 (And.intro good548 (And.intro good548 (And.intro good548 (And.intro good548 (And.intro good552 (True.intro)))))))))
def edges468 : List Edge := [⟨25,⟨1,8,16,2,4,32,64⟩,row528.ts⟩,⟨35,⟨1,2,8,32,4,16,64⟩,row547.ts⟩,⟨37,⟨1,4,8,32,2,16,64⟩,row547.ts⟩,⟨67,⟨1,2,8,4,64,16,32⟩,row550.ts⟩,⟨69,⟨1,4,8,2,64,16,32⟩,row550.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row552.ts⟩]
theorem orbit468 : orbit row468.ts edges468 = true := by decide +kernel
theorem good468 : Good row468.ts := close _ _ valid468 orbit468 (And.intro good528 (And.intro good547 (And.intro good547 (And.intro good550 (And.intro good550 (And.intro good552 (True.intro)))))))
def edges469 : List Edge := [⟨14,⟨2,4,1,8,16,32,64⟩,row512.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row553.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row554.ts⟩]
theorem orbit469 : orbit row469.ts edges469 = true := by decide +kernel
theorem good469 : Good row469.ts := close _ _ valid469 orbit469 (And.intro good512 (And.intro good553 (And.intro good554 (True.intro))))
def edges470 : List Edge := [⟨14,⟨2,4,1,8,16,32,64⟩,row514.ts⟩,⟨21,⟨1,4,2,16,8,32,64⟩,row513.ts⟩,⟨49,⟨2,1,4,16,8,32,64⟩,row554.ts⟩,⟨70,⟨4,1,2,32,64,8,16⟩,row546.ts⟩]
theorem orbit470 : orbit row470.ts edges470 = true := by decide +kernel
theorem good470 : Good row470.ts := close _ _ valid470 orbit470 (And.intro good514 (And.intro good513 (And.intro good554 (And.intro good546 (True.intro)))))
def edges471 : List Edge := [⟨25,⟨1,2,8,4,16,32,64⟩,row531.ts⟩,⟨38,⟨1,2,4,8,16,32,64⟩,row553.ts⟩]
theorem orbit471 : orbit row471.ts edges471 = true := by decide +kernel
theorem good471 : Good row471.ts := close _ _ valid471 orbit471 (And.intro good531 (And.intro good553 (True.intro)))
def edges472 : List Edge := [⟨14,⟨2,4,1,8,16,64,32⟩,row515.ts⟩,⟨38,⟨1,2,4,8,16,32,64⟩,row554.ts⟩]
theorem orbit472 : orbit row472.ts edges472 = true := by decide +kernel
theorem good472 : Good row472.ts := close _ _ valid472 orbit472 (And.intro good515 (And.intro good554 (True.intro)))
def edges473 : List Edge := [⟨21,⟨4,1,16,2,8,32,64⟩,row513.ts⟩,⟨25,⟨1,2,8,4,16,32,64⟩,row532.ts⟩,⟨38,⟨2,1,4,16,8,32,64⟩,row554.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row555.ts⟩]
theorem orbit473 : orbit row473.ts edges473 = true := by decide +kernel
theorem good473 : Good row473.ts := close _ _ valid473 orbit473 (And.intro good513 (And.intro good532 (And.intro good554 (And.intro good555 (True.intro)))))
def edges474 : List Edge := [⟨21,⟨4,1,16,2,8,32,64⟩,row514.ts⟩,⟨25,⟨1,2,8,16,4,32,64⟩,row532.ts⟩,⟨69,⟨1,2,4,8,16,32,64⟩,row555.ts⟩]
theorem orbit474 : orbit row474.ts edges474 = true := by decide +kernel
theorem good474 : Good row474.ts := close _ _ valid474 orbit474 (And.intro good514 (And.intro good532 (And.intro good555 (True.intro))))
def edges475 : List Edge := [⟨25,⟨1,2,8,16,4,32,64⟩,row534.ts⟩,⟨26,⟨2,1,8,16,32,4,64⟩,row534.ts⟩,⟨37,⟨1,2,4,32,8,16,64⟩,row534.ts⟩,⟨38,⟨2,1,4,32,16,8,64⟩,row534.ts⟩]
theorem orbit475 : orbit row475.ts edges475 = true := by decide +kernel
theorem good475 : Good row475.ts := close _ _ valid475 orbit475 (And.intro good534 (And.intro good534 (And.intro good534 (And.intro good534 (True.intro)))))
def edges476 : List Edge := [⟨14,⟨2,1,4,8,16,32,64⟩,row521.ts⟩,⟨26,⟨2,1,16,8,4,32,64⟩,row540.ts⟩,⟨38,⟨2,1,32,4,8,16,64⟩,row540.ts⟩,⟨67,⟨2,1,64,4,8,16,32⟩,row539.ts⟩]
theorem orbit476 : orbit row476.ts edges476 = true := by decide +kernel
theorem good476 : Good row476.ts := close _ _ valid476 orbit476 (And.intro good521 (And.intro good540 (And.intro good540 (And.intro good539 (True.intro)))))
def edges477 : List Edge := [⟨25,⟨1,2,8,4,16,32,64⟩,row541.ts⟩,⟨67,⟨1,2,4,64,8,16,32⟩,row534.ts⟩,⟨70,⟨4,1,2,64,8,16,32⟩,row554.ts⟩]
theorem orbit477 : orbit row477.ts edges477 = true := by decide +kernel
theorem good477 : Good row477.ts := close _ _ valid477 orbit477 (And.intro good541 (And.intro good534 (And.intro good554 (True.intro))))
def edges478 : List Edge := [⟨21,⟨1,4,16,2,32,64,8⟩,row518.ts⟩,⟨25,⟨1,2,8,4,16,32,64⟩,row542.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row555.ts⟩,⟨35,⟨1,2,32,4,16,8,64⟩,row540.ts⟩,⟨67,⟨1,2,64,4,16,8,32⟩,row540.ts⟩]
theorem orbit478 : orbit row478.ts edges478 = true := by decide +kernel
theorem good478 : Good row478.ts := close _ _ valid478 orbit478 (And.intro good518 (And.intro good542 (And.intro good555 (And.intro good540 (And.intro good540 (True.intro))))))
def edges479 : List Edge := [⟨25,⟨1,8,2,4,16,64,32⟩,row541.ts⟩,⟨41,⟨1,8,4,2,32,64,16⟩,row541.ts⟩]
theorem orbit479 : orbit row479.ts edges479 = true := by decide +kernel
theorem good479 : Good row479.ts := close _ _ valid479 orbit479 (And.intro good541 (And.intro good541 (True.intro)))
def edges480 : List Edge := [⟨14,⟨1,2,4,8,16,32,64⟩,row522.ts⟩]
theorem orbit480 : orbit row480.ts edges480 = true := by decide +kernel
theorem good480 : Good row480.ts := close _ _ valid480 orbit480 (And.intro good522 (True.intro))
def edges481 : List Edge := [⟨21,⟨1,4,2,16,8,32,64⟩,row538.ts⟩,⟨22,⟨1,2,4,8,16,32,64⟩,row555.ts⟩,⟨25,⟨1,8,2,4,16,32,64⟩,row542.ts⟩,⟨41,⟨1,4,8,2,32,64,16⟩,row551.ts⟩,⟨73,⟨1,4,8,2,64,32,16⟩,row551.ts⟩]
theorem orbit481 : orbit row481.ts edges481 = true := by decide +kernel
theorem good481 : Good row481.ts := close _ _ valid481 orbit481 (And.intro good538 (And.intro good555 (And.intro good542 (And.intro good551 (And.intro good551 (True.intro))))))
def edges482 : List Edge := [⟨21,⟨1,4,2,16,8,32,64⟩,row540.ts⟩,⟨25,⟨1,8,2,16,4,64,32⟩,row540.ts⟩,⟨41,⟨1,8,4,2,32,64,16⟩,row551.ts⟩,⟨69,⟨1,4,8,2,64,32,16⟩,row551.ts⟩]
theorem orbit482 : orbit row482.ts edges482 = true := by decide +kernel
theorem good482 : Good row482.ts := close _ _ valid482 orbit482 (And.intro good540 (And.intro good540 (And.intro good551 (And.intro good551 (True.intro)))))
def edges483 : List Edge := [⟨14,⟨2,4,8,1,32,64,16⟩,row519.ts⟩,⟨22,⟨2,1,4,16,8,32,64⟩,row555.ts⟩,⟨26,⟨2,1,8,16,4,32,64⟩,row555.ts⟩]
theorem orbit483 : orbit row483.ts edges483 = true := by decide +kernel
theorem good483 : Good row483.ts := close _ _ valid483 orbit483 (And.intro good519 (And.intro good555 (And.intro good555 (True.intro))))
def edges484 : List Edge := [⟨67,⟨2,1,64,4,8,16,32⟩,row535.ts⟩,⟨69,⟨1,4,2,8,64,16,32⟩,row555.ts⟩,⟨73,⟨1,8,2,4,64,16,32⟩,row555.ts⟩]
theorem orbit484 : orbit row484.ts edges484 = true := by decide +kernel
theorem good484 : Good row484.ts := close _ _ valid484 orbit484 (And.intro good535 (And.intro good555 (And.intro good555 (True.intro))))
def edges485 : List Edge := [⟨21,⟨1,4,16,2,32,8,64⟩,row550.ts⟩,⟨25,⟨1,8,16,2,64,4,32⟩,row550.ts⟩,⟨35,⟨1,2,32,4,16,8,64⟩,row550.ts⟩,⟨41,⟨1,8,32,4,64,2,16⟩,row550.ts⟩,⟨67,⟨1,2,64,8,16,4,32⟩,row550.ts⟩,⟨69,⟨1,4,64,8,32,2,16⟩,row550.ts⟩]
theorem orbit485 : orbit row485.ts edges485 = true := by decide +kernel
theorem good485 : Good row485.ts := close _ _ valid485 orbit485 (And.intro good550 (And.intro good550 (And.intro good550 (And.intro good550 (And.intro good550 (And.intro good550 (True.intro)))))))
def edges486 : List Edge := [⟨35,⟨2,1,32,4,8,16,64⟩,row541.ts⟩,⟨67,⟨2,1,64,4,8,16,32⟩,row541.ts⟩]
theorem orbit486 : orbit row486.ts edges486 = true := by decide +kernel
theorem good486 : Good row486.ts := close _ _ valid486 orbit486 (And.intro good541 (And.intro good541 (True.intro)))
def edges487 : List Edge := [⟨14,⟨2,4,8,1,16,32,64⟩,row504.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row556.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row557.ts⟩,⟨74,⟨1,2,8,4,16,32,64⟩,row557.ts⟩,⟨76,⟨1,4,8,2,16,32,64⟩,row557.ts⟩]
theorem orbit487 : orbit row487.ts edges487 = true := by decide +kernel
theorem good487 : Good row487.ts := close _ _ valid487 orbit487 (And.intro good504 (And.intro good556 (And.intro good557 (And.intro good557 (And.intro good557 (True.intro))))))
def edges488 : List Edge := [⟨19,⟨2,1,16,4,8,32,64⟩,row531.ts⟩,⟨44,⟨1,2,4,8,16,32,64⟩,row556.ts⟩]
theorem orbit488 : orbit row488.ts edges488 = true := by decide +kernel
theorem good488 : Good row488.ts := close _ _ valid488 orbit488 (And.intro good531 (And.intro good556 (True.intro)))
def edges489 : List Edge := [⟨14,⟨2,4,8,1,16,32,64⟩,row505.ts⟩,⟨19,⟨2,1,16,4,8,32,64⟩,row532.ts⟩,⟨44,⟨1,2,4,8,16,32,64⟩,row557.ts⟩,⟨74,⟨1,2,4,8,16,32,64⟩,row558.ts⟩,⟨76,⟨1,2,4,8,16,32,64⟩,row559.ts⟩]
theorem orbit489 : orbit row489.ts edges489 = true := by decide +kernel
theorem good489 : Good row489.ts := close _ _ valid489 orbit489 (And.intro good505 (And.intro good532 (And.intro good557 (And.intro good558 (And.intro good559 (True.intro))))))
def edges490 : List Edge := [⟨14,⟨2,4,8,1,16,32,64⟩,row506.ts⟩,⟨44,⟨1,4,8,2,16,32,64⟩,row557.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row559.ts⟩,⟨74,⟨1,2,8,4,16,32,64⟩,row559.ts⟩]
theorem orbit490 : orbit row490.ts edges490 = true := by decide +kernel
theorem good490 : Good row490.ts := close _ _ valid490 orbit490 (And.intro good506 (And.intro good557 (And.intro good559 (And.intro good559 (True.intro)))))
def edges491 : List Edge := [⟨14,⟨2,4,8,1,16,32,64⟩,row516.ts⟩,⟨19,⟨2,1,16,4,8,32,64⟩,row542.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row558.ts⟩,⟨35,⟨2,1,32,4,8,16,64⟩,row542.ts⟩,⟨44,⟨1,2,4,8,32,16,64⟩,row558.ts⟩,⟨67,⟨2,1,64,4,8,16,32⟩,row542.ts⟩,⟨76,⟨1,2,4,8,64,16,32⟩,row558.ts⟩]
theorem orbit491 : orbit row491.ts edges491 = true := by decide +kernel
theorem good491 : Good row491.ts := close _ _ valid491 orbit491 (And.intro good516 (And.intro good542 (And.intro good558 (And.intro good542 (And.intro good558 (And.intro good542 (And.intro good558 (True.intro))))))))
def edges492 : List Edge := [⟨14,⟨2,4,8,1,16,32,64⟩,row517.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row559.ts⟩,⟨44,⟨1,2,4,8,32,16,64⟩,row559.ts⟩,⟨67,⟨2,1,4,64,8,16,32⟩,row555.ts⟩,⟨74,⟨1,2,4,8,64,16,32⟩,row558.ts⟩]
theorem orbit492 : orbit row492.ts edges492 = true := by decide +kernel
theorem good492 : Good row492.ts := close _ _ valid492 orbit492 (And.intro good517 (And.intro good559 (And.intro good559 (And.intro good555 (And.intro good558 (True.intro))))))
def edges493 : List Edge := [⟨14,⟨2,4,8,1,16,32,64⟩,row520.ts⟩,⟨28,⟨1,4,8,2,16,32,64⟩,row559.ts⟩,⟨42,⟨1,2,8,4,32,16,64⟩,row559.ts⟩,⟨70,⟨1,2,4,8,64,16,32⟩,row559.ts⟩]
theorem orbit493 : orbit row493.ts edges493 = true := by decide +kernel
theorem good493 : Good row493.ts := close _ _ valid493 orbit493 (And.intro good520 (And.intro good559 (And.intro good559 (And.intro good559 (True.intro)))))
def edges494 : List Edge := [⟨13,⟨1,4,8,2,32,64,16⟩,row544.ts⟩,⟨21,⟨1,4,16,2,32,64,8⟩,row551.ts⟩,⟨25,⟨1,8,16,2,32,64,4⟩,row551.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row560.ts⟩]
theorem orbit494 : orbit row494.ts edges494 = true := by decide +kernel
theorem good494 : Good row494.ts := close _ _ valid494 orbit494 (And.intro good544 (And.intro good551 (And.intro good551 (And.intro good560 (True.intro)))))
def edges495 : List Edge := [⟨13,⟨1,4,8,2,32,64,16⟩,row545.ts⟩,⟨21,⟨1,4,16,2,32,64,8⟩,row545.ts⟩,⟨25,⟨1,8,16,2,32,64,4⟩,row545.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row560.ts⟩,⟨35,⟨1,2,32,4,8,16,64⟩,row545.ts⟩,⟨67,⟨1,2,64,4,8,16,32⟩,row545.ts⟩,⟨97,⟨1,32,64,4,8,16,2⟩,row545.ts⟩,⟨98,⟨1,4,2,32,64,8,16⟩,row560.ts⟩]
theorem orbit495 : orbit row495.ts edges495 = true := by decide +kernel
theorem good495 : Good row495.ts := close _ _ valid495 orbit495 (And.intro good545 (And.intro good545 (And.intro good545 (And.intro good560 (And.intro good545 (And.intro good545 (And.intro good545 (And.intro good560 (True.intro)))))))))
def edges496 : List Edge := [⟨35,⟨1,2,32,4,8,16,64⟩,row546.ts⟩,⟨49,⟨1,16,32,64,2,4,8⟩,row555.ts⟩,⟨67,⟨1,64,2,16,32,4,8⟩,row555.ts⟩]
theorem orbit496 : orbit row496.ts edges496 = true := by decide +kernel
theorem good496 : Good row496.ts := close _ _ valid496 orbit496 (And.intro good546 (And.intro good555 (And.intro good555 (True.intro))))
def edges497 : List Edge := [⟨35,⟨32,1,2,64,4,8,16⟩,row554.ts⟩,⟨67,⟨64,1,2,32,8,4,16⟩,row554.ts⟩]
theorem orbit497 : orbit row497.ts edges497 = true := by decide +kernel
theorem good497 : Good row497.ts := close _ _ valid497 orbit497 (And.intro good554 (And.intro good554 (True.intro)))
def edges498 : List Edge := [⟨13,⟨1,4,8,2,16,32,64⟩,row553.ts⟩,⟨50,⟨1,2,4,8,16,32,64⟩,row561.ts⟩]
theorem orbit498 : orbit row498.ts edges498 = true := by decide +kernel
theorem good498 : Good row498.ts := close _ _ valid498 orbit498 (And.intro good553 (And.intro good561 (True.intro)))
def edges276 : List Edge := [⟨26,⟨1,2,4,8,16,32,64⟩,row401.ts⟩,⟨28,⟨1,4,2,8,16,32,64⟩,row401.ts⟩,⟨35,⟨1,2,4,8,16,32,64⟩,row402.ts⟩,⟨37,⟨1,4,2,8,16,32,64⟩,row402.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row402.ts⟩,⟨69,⟨1,4,2,8,16,64,32⟩,row402.ts⟩]
theorem orbit276 : orbit row276.ts edges276 = true := by decide +kernel
theorem good276 : Good row276.ts := close _ _ valid276 orbit276 (And.intro good401 (And.intro good401 (And.intro good402 (And.intro good402 (And.intro good402 (And.intro good402 (True.intro)))))))
def edges277 : List Edge := [⟨25,⟨1,2,4,8,16,32,64⟩,row402.ts⟩,⟨26,⟨2,1,4,8,16,32,64⟩,row402.ts⟩,⟨37,⟨1,2,4,8,16,32,64⟩,row403.ts⟩,⟨38,⟨2,1,4,8,16,32,64⟩,row403.ts⟩,⟨67,⟨1,2,4,8,16,32,64⟩,row404.ts⟩,⟨69,⟨1,2,4,8,16,32,64⟩,row405.ts⟩,⟨70,⟨2,1,4,8,16,32,64⟩,row405.ts⟩]
theorem orbit277 : orbit row277.ts edges277 = true := by decide +kernel
theorem good277 : Good row277.ts := close _ _ valid277 orbit277 (And.intro good402 (And.intro good402 (And.intro good403 (And.intro good403 (And.intro good404 (And.intro good405 (And.intro good405 (True.intro))))))))
def edges278 : List Edge := [⟨22,⟨1,2,4,8,16,32,64⟩,row402.ts⟩,⟨26,⟨1,2,8,4,16,32,64⟩,row402.ts⟩,⟨37,⟨1,2,4,8,16,32,64⟩,row406.ts⟩,⟨41,⟨1,2,8,4,16,32,64⟩,row406.ts⟩,⟨67,⟨1,2,4,8,16,32,64⟩,row407.ts⟩,⟨69,⟨1,2,4,8,16,32,64⟩,row408.ts⟩,⟨73,⟨1,2,8,4,16,32,64⟩,row408.ts⟩]
theorem orbit278 : orbit row278.ts edges278 = true := by decide +kernel
theorem good278 : Good row278.ts := close _ _ valid278 orbit278 (And.intro good402 (And.intro good402 (And.intro good406 (And.intro good406 (And.intro good407 (And.intro good408 (And.intro good408 (True.intro))))))))
def edges279 : List Edge := [⟨22,⟨2,4,1,8,16,32,64⟩,row401.ts⟩,⟨25,⟨1,8,2,4,16,32,64⟩,row401.ts⟩,⟨38,⟨1,2,4,8,16,32,64⟩,row409.ts⟩,⟨41,⟨2,1,8,4,16,32,64⟩,row409.ts⟩,⟨70,⟨1,2,4,8,16,64,32⟩,row409.ts⟩,⟨73,⟨2,1,8,4,16,64,32⟩,row409.ts⟩]
theorem orbit279 : orbit row279.ts edges279 = true := by decide +kernel
theorem good279 : Good row279.ts := close _ _ valid279 orbit279 (And.intro good401 (And.intro good401 (And.intro good409 (And.intro good409 (And.intro good409 (And.intro good409 (True.intro)))))))
def edges280 : List Edge := [⟨22,⟨2,1,4,8,16,32,64⟩,row402.ts⟩,⟨25,⟨1,2,8,4,16,32,64⟩,row402.ts⟩,⟨38,⟨1,2,4,8,16,32,64⟩,row410.ts⟩,⟨41,⟨2,1,8,4,16,32,64⟩,row410.ts⟩,⟨67,⟨1,2,4,8,16,32,64⟩,row411.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row412.ts⟩,⟨73,⟨2,1,8,4,16,32,64⟩,row412.ts⟩]
theorem orbit280 : orbit row280.ts edges280 = true := by decide +kernel
theorem good280 : Good row280.ts := close _ _ valid280 orbit280 (And.intro good402 (And.intro good402 (And.intro good410 (And.intro good410 (And.intro good411 (And.intro good412 (And.intro good412 (True.intro))))))))
def edges281 : List Edge := [⟨22,⟨2,4,1,8,16,32,64⟩,row402.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row409.ts⟩,⟨35,⟨1,2,4,8,16,32,64⟩,row410.ts⟩,⟨41,⟨1,2,4,8,16,32,64⟩,row413.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row412.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row414.ts⟩]
theorem orbit281 : orbit row281.ts edges281 = true := by decide +kernel
theorem good281 : Good row281.ts := close _ _ valid281 orbit281 (And.intro good402 (And.intro good409 (And.intro good410 (And.intro good413 (And.intro good412 (And.intro good414 (True.intro)))))))
def edges282 : List Edge := [⟨22,⟨1,2,4,8,16,32,64⟩,row403.ts⟩,⟨25,⟨1,2,4,8,16,32,64⟩,row406.ts⟩,⟨38,⟨1,2,4,8,32,16,64⟩,row403.ts⟩,⟨41,⟨1,2,4,8,32,16,64⟩,row406.ts⟩,⟨67,⟨1,2,4,8,16,32,64⟩,row415.ts⟩,⟨69,⟨1,4,2,8,16,32,64⟩,row415.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row416.ts⟩,⟨73,⟨1,2,4,8,16,32,64⟩,row417.ts⟩]
theorem orbit282 : orbit row282.ts edges282 = true := by decide +kernel
theorem good282 : Good row282.ts := close _ _ valid282 orbit282 (And.intro good403 (And.intro good406 (And.intro good403 (And.intro good406 (And.intro good415 (And.intro good415 (And.intro good416 (And.intro good417 (True.intro)))))))))
def edges283 : List Edge := [⟨22,⟨2,1,4,8,16,32,64⟩,row403.ts⟩,⟨26,⟨1,2,4,8,16,32,64⟩,row410.ts⟩,⟨37,⟨1,2,4,8,32,16,64⟩,row403.ts⟩,⟨41,⟨2,1,4,8,32,16,64⟩,row410.ts⟩,⟨67,⟨1,2,4,8,16,32,64⟩,row418.ts⟩,⟨69,⟨1,2,4,8,16,32,64⟩,row419.ts⟩,⟨70,⟨2,1,4,8,32,16,64⟩,row419.ts⟩]
theorem orbit283 : orbit row283.ts edges283 = true := by decide +kernel
theorem good283 : Good row283.ts := close _ _ valid283 orbit283 (And.intro good403 (And.intro good410 (And.intro good403 (And.intro good410 (And.intro good418 (And.intro good419 (And.intro good419 (True.intro))))))))
def edges284 : List Edge := [⟨25,⟨1,2,8,4,16,32,64⟩,row406.ts⟩,⟨26,⟨2,1,8,4,16,32,64⟩,row410.ts⟩,⟨37,⟨1,2,4,8,32,16,64⟩,row406.ts⟩,⟨38,⟨2,1,4,8,32,16,64⟩,row410.ts⟩,⟨67,⟨1,2,4,8,16,32,64⟩,row420.ts⟩,⟨69,⟨1,2,4,8,16,32,64⟩,row421.ts⟩,⟨73,⟨1,2,8,4,32,16,64⟩,row421.ts⟩]
theorem orbit284 : orbit row284.ts edges284 = true := by decide +kernel
theorem good284 : Good row284.ts := close _ _ valid284 orbit284 (And.intro good406 (And.intro good410 (And.intro good406 (And.intro good410 (And.intro good420 (And.intro good421 (And.intro good421 (True.intro))))))))
def edges285 : List Edge := [⟨22,⟨1,2,4,8,16,32,64⟩,row404.ts⟩,⟨25,⟨1,2,4,8,16,32,64⟩,row407.ts⟩,⟨26,⟨1,2,4,8,16,32,64⟩,row411.ts⟩,⟨37,⟨1,2,4,8,16,32,64⟩,row415.ts⟩,⟨38,⟨1,2,4,8,16,32,64⟩,row418.ts⟩,⟨41,⟨1,2,4,8,16,32,64⟩,row420.ts⟩,⟨69,⟨1,2,4,8,16,64,32⟩,row415.ts⟩,⟨70,⟨1,2,4,8,16,64,32⟩,row418.ts⟩,⟨73,⟨1,2,4,8,16,64,32⟩,row420.ts⟩]
theorem orbit285 : orbit row285.ts edges285 = true := by decide +kernel
theorem good285 : Good row285.ts := close _ _ valid285 orbit285 (And.intro good404 (And.intro good407 (And.intro good411 (And.intro good415 (And.intro good418 (And.intro good420 (And.intro good415 (And.intro good418 (And.intro good420 (True.intro))))))))))
def edges286 : List Edge := [⟨22,⟨1,2,4,8,16,32,64⟩,row405.ts⟩,⟨25,⟨1,2,4,8,16,32,64⟩,row408.ts⟩,⟨37,⟨1,4,2,8,16,32,64⟩,row415.ts⟩,⟨38,⟨1,2,4,8,16,32,64⟩,row419.ts⟩,⟨41,⟨1,2,4,8,16,32,64⟩,row421.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row415.ts⟩,⟨70,⟨1,4,2,8,16,64,32⟩,row419.ts⟩,⟨73,⟨1,4,2,8,16,64,32⟩,row421.ts⟩]
theorem orbit286 : orbit row286.ts edges286 = true := by decide +kernel
theorem good286 : Good row286.ts := close _ _ valid286 orbit286 (And.intro good405 (And.intro good408 (And.intro good415 (And.intro good419 (And.intro good421 (And.intro good415 (And.intro good419 (And.intro good421 (True.intro)))))))))
def edges287 : List Edge := [⟨22,⟨2,1,4,8,16,32,64⟩,row405.ts⟩,⟨26,⟨1,2,4,8,16,32,64⟩,row412.ts⟩,⟨37,⟨1,2,4,8,16,32,64⟩,row416.ts⟩,⟨38,⟨2,1,4,8,32,16,64⟩,row419.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row418.ts⟩,⟨69,⟨1,4,2,8,16,64,32⟩,row419.ts⟩,⟨73,⟨1,2,4,8,16,32,64⟩,row422.ts⟩]
theorem orbit287 : orbit row287.ts edges287 = true := by decide +kernel
theorem good287 : Good row287.ts := close _ _ valid287 orbit287 (And.intro good405 (And.intro good412 (And.intro good416 (And.intro good419 (And.intro good418 (And.intro good419 (And.intro good422 (True.intro))))))))
def edges288 : List Edge := [⟨25,⟨1,2,8,4,16,32,64⟩,row408.ts⟩,⟨26,⟨2,1,8,4,16,32,64⟩,row412.ts⟩,⟨37,⟨1,2,4,8,16,32,64⟩,row417.ts⟩,⟨41,⟨1,2,8,4,32,16,64⟩,row421.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row420.ts⟩,⟨69,⟨1,4,2,8,16,64,32⟩,row421.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row422.ts⟩]
theorem orbit288 : orbit row288.ts edges288 = true := by decide +kernel
theorem good288 : Good row288.ts := close _ _ valid288 orbit288 (And.intro good408 (And.intro good412 (And.intro good417 (And.intro good421 (And.intro good420 (And.intro good421 (And.intro good422 (True.intro))))))))
def edges289 : List Edge := [⟨26,⟨1,2,4,8,16,32,64⟩,row413.ts⟩,⟨28,⟨1,4,2,8,16,32,64⟩,row413.ts⟩,⟨35,⟨2,1,4,8,32,16,64⟩,row410.ts⟩,⟨37,⟨4,1,2,8,32,16,64⟩,row410.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row422.ts⟩,⟨69,⟨1,4,2,8,16,64,32⟩,row422.ts⟩]
theorem orbit289 : orbit row289.ts edges289 = true := by decide +kernel
theorem good289 : Good row289.ts := close _ _ valid289 orbit289 (And.intro good413 (And.intro good413 (And.intro good410 (And.intro good410 (And.intro good422 (And.intro good422 (True.intro)))))))
def edges290 : List Edge := [⟨22,⟨2,4,1,8,16,32,64⟩,row404.ts⟩,⟨26,⟨1,2,4,8,16,32,64⟩,row414.ts⟩,⟨28,⟨1,4,2,8,16,32,64⟩,row414.ts⟩,⟨35,⟨2,1,4,8,32,16,64⟩,row419.ts⟩,⟨37,⟨4,1,2,8,32,16,64⟩,row419.ts⟩,⟨67,⟨2,1,4,8,64,16,32⟩,row419.ts⟩,⟨69,⟨4,1,2,8,64,16,32⟩,row419.ts⟩]
theorem orbit290 : orbit row290.ts edges290 = true := by decide +kernel
theorem good290 : Good row290.ts := close _ _ valid290 orbit290 (And.intro good404 (And.intro good414 (And.intro good414 (And.intro good419 (And.intro good419 (And.intro good419 (And.intro good419 (True.intro))))))))
def edges291 : List Edge := [⟨25,⟨1,8,2,4,16,32,64⟩,row407.ts⟩,⟨26,⟨2,1,8,4,16,32,64⟩,row414.ts⟩,⟨28,⟨4,1,8,2,16,32,64⟩,row414.ts⟩,⟨35,⟨1,2,8,4,32,16,64⟩,row421.ts⟩,⟨37,⟨1,4,8,2,32,16,64⟩,row421.ts⟩,⟨67,⟨1,2,8,4,64,16,32⟩,row421.ts⟩,⟨69,⟨1,4,8,2,64,16,32⟩,row421.ts⟩]
theorem orbit291 : orbit row291.ts edges291 = true := by decide +kernel
theorem good291 : Good row291.ts := close _ _ valid291 orbit291 (And.intro good407 (And.intro good414 (And.intro good414 (And.intro good421 (And.intro good421 (And.intro good421 (And.intro good421 (True.intro))))))))
def edges292 : List Edge := [⟨22,⟨2,4,1,8,16,32,64⟩,row413.ts⟩,⟨25,⟨1,8,2,4,16,32,64⟩,row413.ts⟩,⟨38,⟨2,4,8,1,32,16,64⟩,row413.ts⟩,⟨41,⟨1,8,4,2,32,16,64⟩,row413.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row423.ts⟩,⟨73,⟨2,1,8,4,16,32,64⟩,row423.ts⟩]
theorem orbit292 : orbit row292.ts edges292 = true := by decide +kernel
theorem good292 : Good row292.ts := close _ _ valid292 orbit292 (And.intro good413 (And.intro good413 (And.intro good413 (And.intro good413 (And.intro good423 (And.intro good423 (True.intro)))))))
def edges293 : List Edge := [⟨21,⟨1,4,2,8,16,32,64⟩,row411.ts⟩,⟨22,⟨2,4,1,8,16,32,64⟩,row414.ts⟩,⟨25,⟨8,1,4,2,16,32,64⟩,row414.ts⟩,⟨38,⟨4,1,2,8,32,64,16⟩,row422.ts⟩,⟨41,⟨1,4,8,2,32,64,16⟩,row422.ts⟩,⟨70,⟨4,1,2,8,64,32,16⟩,row422.ts⟩,⟨73,⟨1,4,8,2,64,32,16⟩,row422.ts⟩]
theorem orbit293 : orbit row293.ts edges293 = true := by decide +kernel
theorem good293 : Good row293.ts := close _ _ valid293 orbit293 (And.intro good411 (And.intro good414 (And.intro good414 (And.intro good422 (And.intro good422 (And.intro good422 (And.intro good422 (True.intro))))))))
def edges294 : List Edge := [⟨21,⟨1,4,2,8,16,32,64⟩,row412.ts⟩,⟨22,⟨2,4,1,8,16,64,32⟩,row412.ts⟩,⟨38,⟨4,2,1,8,32,64,16⟩,row422.ts⟩,⟨42,⟨1,2,4,8,16,32,64⟩,row423.ts⟩,⟨69,⟨4,1,2,8,64,32,16⟩,row422.ts⟩,⟨73,⟨2,1,4,8,16,64,32⟩,row423.ts⟩]
theorem orbit294 : orbit row294.ts edges294 = true := by decide +kernel
theorem good294 : Good row294.ts := close _ _ valid294 orbit294 (And.intro good412 (And.intro good412 (And.intro good422 (And.intro good423 (And.intro good422 (And.intro good423 (True.intro)))))))
def edges295 : List Edge := [⟨14,⟨1,2,4,8,16,32,64⟩,row406.ts⟩,⟨22,⟨1,2,4,16,8,32,64⟩,row406.ts⟩,⟨41,⟨1,2,4,8,16,32,64⟩,row424.ts⟩,⟨49,⟨1,2,4,16,8,32,64⟩,row424.ts⟩,⟨67,⟨1,2,4,8,16,32,64⟩,row425.ts⟩,⟨69,⟨1,4,2,8,16,32,64⟩,row425.ts⟩,⟨73,⟨1,2,4,8,16,32,64⟩,row426.ts⟩,⟨81,⟨1,2,4,16,8,32,64⟩,row426.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row427.ts⟩]
theorem orbit295 : orbit row295.ts edges295 = true := by decide +kernel
theorem good295 : Good row295.ts := close _ _ valid295 orbit295 (And.intro good406 (And.intro good406 (And.intro good424 (And.intro good424 (And.intro good425 (And.intro good425 (And.intro good426 (And.intro good426 (And.intro good427 (True.intro))))))))))
def edges296 : List Edge := [⟨14,⟨1,2,4,8,16,32,64⟩,row407.ts⟩,⟨22,⟨1,2,4,16,8,32,64⟩,row407.ts⟩,⟨26,⟨1,2,8,16,4,32,64⟩,row407.ts⟩,⟨37,⟨1,2,4,8,16,32,64⟩,row425.ts⟩,⟨41,⟨1,2,8,4,16,32,64⟩,row425.ts⟩,⟨49,⟨1,2,16,4,8,32,64⟩,row425.ts⟩,⟨69,⟨1,2,4,8,16,64,32⟩,row425.ts⟩,⟨73,⟨1,2,8,4,16,64,32⟩,row425.ts⟩,⟨81,⟨1,2,16,4,8,64,32⟩,row425.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row428.ts⟩]
theorem orbit296 : orbit row296.ts edges296 = true := by decide +kernel
theorem good296 : Good row296.ts := close _ _ valid296 orbit296 (And.intro good407 (And.intro good407 (And.intro good407 (And.intro good425 (And.intro good425 (And.intro good425 (And.intro good425 (And.intro good425 (And.intro good425 (And.intro good428 (True.intro)))))))))))
def edges297 : List Edge := [⟨14,⟨1,2,4,8,16,32,64⟩,row408.ts⟩,⟨22,⟨1,2,4,16,8,32,64⟩,row408.ts⟩,⟨37,⟨1,4,2,8,16,32,64⟩,row425.ts⟩,⟨41,⟨1,2,8,4,16,32,64⟩,row426.ts⟩,⟨49,⟨1,2,16,4,8,32,64⟩,row426.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row425.ts⟩,⟨73,⟨1,4,8,2,16,64,32⟩,row426.ts⟩,⟨81,⟨1,4,16,2,8,64,32⟩,row426.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row429.ts⟩]
theorem orbit297 : orbit row297.ts edges297 = true := by decide +kernel
theorem good297 : Good row297.ts := close _ _ valid297 orbit297 (And.intro good408 (And.intro good408 (And.intro good425 (And.intro good426 (And.intro good426 (And.intro good425 (And.intro good426 (And.intro good426 (And.intro good429 (True.intro))))))))))
def edges298 : List Edge := [⟨37,⟨1,2,4,8,16,32,64⟩,row427.ts⟩,⟨41,⟨1,2,8,4,16,32,64⟩,row427.ts⟩,⟨49,⟨1,2,16,4,8,32,64⟩,row427.ts⟩,⟨67,⟨1,2,4,8,16,32,64⟩,row428.ts⟩,⟨69,⟨1,2,4,8,16,32,64⟩,row429.ts⟩,⟨73,⟨1,2,8,4,16,32,64⟩,row429.ts⟩,⟨81,⟨1,2,16,4,8,32,64⟩,row429.ts⟩]
theorem orbit298 : orbit row298.ts edges298 = true := by decide +kernel
theorem good298 : Good row298.ts := close _ _ valid298 orbit298 (And.intro good427 (And.intro good427 (And.intro good427 (And.intro good428 (And.intro good429 (And.intro good429 (And.intro good429 (True.intro))))))))
def edges299 : List Edge := [⟨14,⟨1,2,4,8,16,32,64⟩,row409.ts⟩,⟨22,⟨1,2,4,16,8,32,64⟩,row409.ts⟩,⟨41,⟨1,2,4,8,16,32,64⟩,row430.ts⟩,⟨49,⟨1,2,4,16,8,32,64⟩,row430.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row431.ts⟩]
theorem orbit299 : orbit row299.ts edges299 = true := by decide +kernel
theorem good299 : Good row299.ts := close _ _ valid299 orbit299 (And.intro good409 (And.intro good409 (And.intro good430 (And.intro good430 (And.intro good431 (True.intro))))))
def edges300 : List Edge := [⟨14,⟨2,1,8,4,16,32,64⟩,row409.ts⟩,⟨25,⟨1,8,16,2,4,32,64⟩,row402.ts⟩,⟨38,⟨1,2,4,8,16,32,64⟩,row430.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row432.ts⟩,⟨73,⟨1,2,4,8,16,32,64⟩,row433.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row434.ts⟩]
theorem orbit300 : orbit row300.ts edges300 = true := by decide +kernel
theorem good300 : Good row300.ts := close _ _ valid300 orbit300 (And.intro good409 (And.intro good402 (And.intro good430 (And.intro good432 (And.intro good433 (And.intro good434 (True.intro)))))))
def edges301 : List Edge := [⟨14,⟨1,2,4,8,16,32,64⟩,row410.ts⟩,⟨22,⟨1,2,4,16,8,32,64⟩,row410.ts⟩,⟨41,⟨1,2,4,8,16,32,64⟩,row435.ts⟩,⟨49,⟨1,2,4,16,8,32,64⟩,row435.ts⟩,⟨67,⟨1,2,4,8,16,32,64⟩,row436.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row437.ts⟩]
theorem orbit301 : orbit row301.ts edges301 = true := by decide +kernel
theorem good301 : Good row301.ts := close _ _ valid301 orbit301 (And.intro good410 (And.intro good410 (And.intro good435 (And.intro good435 (And.intro good436 (And.intro good437 (True.intro)))))))
def edges302 : List Edge := [⟨14,⟨2,1,8,4,16,32,64⟩,row410.ts⟩,⟨25,⟨1,2,8,16,4,32,64⟩,row406.ts⟩,⟨38,⟨1,2,4,8,16,32,64⟩,row435.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row438.ts⟩,⟨67,⟨1,2,4,8,16,32,64⟩,row439.ts⟩,⟨73,⟨1,2,4,8,16,32,64⟩,row440.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row441.ts⟩]
theorem orbit302 : orbit row302.ts edges302 = true := by decide +kernel
theorem good302 : Good row302.ts := close _ _ valid302 orbit302 (And.intro good410 (And.intro good406 (And.intro good435 (And.intro good438 (And.intro good439 (And.intro good440 (And.intro good441 (True.intro))))))))
def edges303 : List Edge := [⟨14,⟨1,2,4,8,16,32,64⟩,row411.ts⟩,⟨22,⟨1,2,4,16,8,32,64⟩,row411.ts⟩,⟨25,⟨1,2,8,16,4,32,64⟩,row407.ts⟩,⟨38,⟨1,2,4,8,16,32,64⟩,row436.ts⟩,⟨41,⟨1,2,4,8,16,32,64⟩,row439.ts⟩,⟨49,⟨1,2,4,16,8,32,64⟩,row439.ts⟩,⟨70,⟨1,2,4,8,16,64,32⟩,row436.ts⟩,⟨73,⟨1,2,4,8,16,64,32⟩,row439.ts⟩,⟨81,⟨1,2,4,16,8,64,32⟩,row439.ts⟩]
theorem orbit303 : orbit row303.ts edges303 = true := by decide +kernel
theorem good303 : Good row303.ts := close _ _ valid303 orbit303 (And.intro good411 (And.intro good411 (And.intro good407 (And.intro good436 (And.intro good439 (And.intro good439 (And.intro good436 (And.intro good439 (And.intro good439 (True.intro))))))))))
def edges304 : List Edge := [⟨14,⟨1,2,4,8,16,32,64⟩,row412.ts⟩,⟨22,⟨1,2,4,16,8,32,64⟩,row412.ts⟩,⟨38,⟨1,2,4,8,16,32,64⟩,row437.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row436.ts⟩,⟨73,⟨1,2,4,8,16,32,64⟩,row442.ts⟩,⟨81,⟨1,2,4,16,8,32,64⟩,row442.ts⟩]
theorem orbit304 : orbit row304.ts edges304 = true := by decide +kernel
theorem good304 : Good row304.ts := close _ _ valid304 orbit304 (And.intro good412 (And.intro good412 (And.intro good437 (And.intro good436 (And.intro good442 (And.intro good442 (True.intro)))))))
def edges305 : List Edge := [⟨14,⟨2,1,8,4,16,32,64⟩,row412.ts⟩,⟨25,⟨1,2,8,16,4,32,64⟩,row408.ts⟩,⟨41,⟨1,2,4,8,16,32,64⟩,row440.ts⟩,⟨49,⟨1,2,4,16,8,32,64⟩,row441.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row439.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row442.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row443.ts⟩]
theorem orbit305 : orbit row305.ts edges305 = true := by decide +kernel
theorem good305 : Good row305.ts := close _ _ valid305 orbit305 (And.intro good412 (And.intro good408 (And.intro good440 (And.intro good441 (And.intro good439 (And.intro good442 (And.intro good443 (True.intro))))))))
def edges306 : List Edge := [⟨14,⟨1,2,4,8,16,32,64⟩,row413.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row430.ts⟩,⟨35,⟨1,2,4,8,16,32,64⟩,row435.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row444.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row442.ts⟩]
theorem orbit306 : orbit row306.ts edges306 = true := by decide +kernel
theorem good306 : Good row306.ts := close _ _ valid306 orbit306 (And.intro good413 (And.intro good430 (And.intro good435 (And.intro good444 (And.intro good442 (True.intro))))))
def edges307 : List Edge := [⟨14,⟨1,2,4,8,16,32,64⟩,row414.ts⟩,⟨22,⟨1,2,4,16,8,32,64⟩,row414.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row431.ts⟩,⟨35,⟨1,2,4,8,16,32,64⟩,row437.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row437.ts⟩]
theorem orbit307 : orbit row307.ts edges307 = true := by decide +kernel
theorem good307 : Good row307.ts := close _ _ valid307 orbit307 (And.intro good414 (And.intro good414 (And.intro good431 (And.intro good437 (And.intro good437 (True.intro))))))
def edges308 : List Edge := [⟨25,⟨1,8,16,2,4,32,64⟩,row406.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row432.ts⟩,⟨35,⟨1,2,4,8,16,32,64⟩,row438.ts⟩,⟨38,⟨1,2,4,8,16,32,64⟩,row444.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row443.ts⟩,⟨73,⟨1,2,4,8,16,32,64⟩,row445.ts⟩,⟨81,⟨1,2,4,16,8,32,64⟩,row445.ts⟩]
theorem orbit308 : orbit row308.ts edges308 = true := by decide +kernel
theorem good308 : Good row308.ts := close _ _ valid308 orbit308 (And.intro good406 (And.intro good432 (And.intro good438 (And.intro good444 (And.intro good443 (And.intro good445 (And.intro good445 (True.intro))))))))
def edges309 : List Edge := [⟨14,⟨2,1,8,4,16,32,64⟩,row414.ts⟩,⟨25,⟨1,8,2,16,4,32,64⟩,row407.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row433.ts⟩,⟨35,⟨1,2,4,8,16,32,64⟩,row440.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row445.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row440.ts⟩,⟨81,⟨1,2,4,8,16,64,32⟩,row445.ts⟩]
theorem orbit309 : orbit row309.ts edges309 = true := by decide +kernel
theorem good309 : Good row309.ts := close _ _ valid309 orbit309 (And.intro good414 (And.intro good407 (And.intro good433 (And.intro good440 (And.intro good445 (And.intro good440 (And.intro good445 (True.intro))))))))
def edges310 : List Edge := [⟨25,⟨1,8,16,2,4,32,64⟩,row408.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row434.ts⟩,⟨35,⟨1,2,4,8,16,32,64⟩,row441.ts⟩,⟨49,⟨1,2,4,16,8,32,64⟩,row445.ts⟩,⟨67,⟨1,2,4,16,8,64,32⟩,row441.ts⟩,⟨73,⟨1,2,4,8,16,64,32⟩,row445.ts⟩]
theorem orbit310 : orbit row310.ts edges310 = true := by decide +kernel
theorem good310 : Good row310.ts := close _ _ valid310 orbit310 (And.intro good408 (And.intro good434 (And.intro good441 (And.intro good445 (And.intro good441 (And.intro good445 (True.intro)))))))
def edges311 : List Edge := [⟨14,⟨1,2,4,8,16,32,64⟩,row415.ts⟩,⟨22,⟨1,2,4,16,8,32,64⟩,row415.ts⟩,⟨25,⟨1,2,4,8,16,32,64⟩,row425.ts⟩,⟨38,⟨1,2,4,32,8,16,64⟩,row415.ts⟩,⟨41,⟨1,2,4,8,32,16,64⟩,row425.ts⟩,⟨49,⟨1,2,4,16,32,8,64⟩,row425.ts⟩,⟨69,⟨1,2,4,8,16,32,64⟩,row446.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row447.ts⟩,⟨73,⟨1,2,4,8,16,32,64⟩,row448.ts⟩,⟨81,⟨1,2,4,16,8,32,64⟩,row448.ts⟩,⟨97,⟨1,2,4,32,8,16,64⟩,row448.ts⟩]
theorem orbit311 : orbit row311.ts edges311 = true := by decide +kernel
theorem good311 : Good row311.ts := close _ _ valid311 orbit311 (And.intro good415 (And.intro good415 (And.intro good425 (And.intro good415 (And.intro good425 (And.intro good425 (And.intro good446 (And.intro good447 (And.intro good448 (And.intro good448 (And.intro good448 (True.intro))))))))))))
def edges312 : List Edge := [⟨14,⟨1,2,4,8,16,32,64⟩,row416.ts⟩,⟨22,⟨1,2,4,16,8,32,64⟩,row416.ts⟩,⟨38,⟨1,2,4,32,8,16,64⟩,row416.ts⟩,⟨67,⟨1,2,4,8,16,32,64⟩,row447.ts⟩,⟨69,⟨1,4,2,8,16,32,64⟩,row447.ts⟩,⟨73,⟨1,2,4,8,16,32,64⟩,row449.ts⟩,⟨81,⟨1,2,4,16,8,32,64⟩,row449.ts⟩,⟨97,⟨1,2,4,32,8,16,64⟩,row449.ts⟩]
theorem orbit312 : orbit row312.ts edges312 = true := by decide +kernel
theorem good312 : Good row312.ts := close _ _ valid312 orbit312 (And.intro good416 (And.intro good416 (And.intro good416 (And.intro good447 (And.intro good447 (And.intro good449 (And.intro good449 (And.intro good449 (True.intro)))))))))
def edges313 : List Edge := [⟨14,⟨1,2,4,8,16,32,64⟩,row417.ts⟩,⟨25,⟨1,2,4,8,16,32,64⟩,row426.ts⟩,⟨41,⟨1,2,4,8,32,16,64⟩,row426.ts⟩,⟨49,⟨1,2,4,16,32,8,64⟩,row427.ts⟩,⟨67,⟨1,2,4,8,16,32,64⟩,row448.ts⟩,⟨69,⟨1,4,2,8,16,32,64⟩,row448.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row449.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row450.ts⟩,⟨97,⟨1,2,4,8,32,16,64⟩,row450.ts⟩]
theorem orbit313 : orbit row313.ts edges313 = true := by decide +kernel
theorem good313 : Good row313.ts := close _ _ valid313 orbit313 (And.intro good417 (And.intro good426 (And.intro good426 (And.intro good427 (And.intro good448 (And.intro good448 (And.intro good449 (And.intro good450 (And.intro good450 (True.intro))))))))))
def edges314 : List Edge := [⟨14,⟨1,2,4,8,16,32,64⟩,row418.ts⟩,⟨22,⟨1,2,4,16,8,32,64⟩,row418.ts⟩,⟨26,⟨1,2,4,8,16,32,64⟩,row436.ts⟩,⟨37,⟨1,2,4,32,8,16,64⟩,row415.ts⟩,⟨41,⟨1,2,8,4,32,16,64⟩,row439.ts⟩,⟨49,⟨1,2,16,4,32,8,64⟩,row439.ts⟩,⟨69,⟨1,2,4,8,16,64,32⟩,row447.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row451.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row452.ts⟩]
theorem orbit314 : orbit row314.ts edges314 = true := by decide +kernel
theorem good314 : Good row314.ts := close _ _ valid314 orbit314 (And.intro good418 (And.intro good418 (And.intro good436 (And.intro good415 (And.intro good439 (And.intro good439 (And.intro good447 (And.intro good451 (And.intro good452 (True.intro))))))))))
def edges315 : List Edge := [⟨14,⟨1,2,4,8,16,32,64⟩,row419.ts⟩,⟨22,⟨1,2,4,16,8,32,64⟩,row419.ts⟩,⟨37,⟨1,4,2,32,8,16,64⟩,row415.ts⟩,⟨41,⟨1,2,8,4,32,16,64⟩,row440.ts⟩,⟨49,⟨1,2,16,4,32,8,64⟩,row440.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row447.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row453.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row454.ts⟩]
theorem orbit315 : orbit row315.ts edges315 = true := by decide +kernel
theorem good315 : Good row315.ts := close _ _ valid315 orbit315 (And.intro good419 (And.intro good419 (And.intro good415 (And.intro good440 (And.intro good440 (And.intro good447 (And.intro good453 (And.intro good454 (True.intro)))))))))
def edges316 : List Edge := [⟨14,⟨2,1,4,8,32,16,64⟩,row419.ts⟩,⟨22,⟨2,1,4,16,32,8,64⟩,row419.ts⟩,⟨26,⟨1,2,4,8,16,32,64⟩,row437.ts⟩,⟨37,⟨1,2,4,32,8,16,64⟩,row416.ts⟩,⟨67,⟨1,2,4,8,16,32,64⟩,row451.ts⟩,⟨69,⟨1,2,4,8,16,32,64⟩,row453.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row455.ts⟩]
theorem orbit316 : orbit row316.ts edges316 = true := by decide +kernel
theorem good316 : Good row316.ts := close _ _ valid316 orbit316 (And.intro good419 (And.intro good419 (And.intro good437 (And.intro good416 (And.intro good451 (And.intro good453 (And.intro good455 (True.intro))))))))
def edges317 : List Edge := [⟨37,⟨1,2,4,32,8,16,64⟩,row417.ts⟩,⟨41,⟨1,2,8,4,32,16,64⟩,row441.ts⟩,⟨49,⟨1,2,16,4,32,8,64⟩,row441.ts⟩,⟨67,⟨1,2,4,8,16,32,64⟩,row452.ts⟩,⟨69,⟨1,2,4,8,16,32,64⟩,row454.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row455.ts⟩]
theorem orbit317 : orbit row317.ts edges317 = true := by decide +kernel
theorem good317 : Good row317.ts := close _ _ valid317 orbit317 (And.intro good417 (And.intro good441 (And.intro good441 (And.intro good452 (And.intro good454 (And.intro good455 (True.intro)))))))
def edges318 : List Edge := [⟨25,⟨1,2,8,16,4,32,64⟩,row424.ts⟩,⟨26,⟨1,2,4,8,16,32,64⟩,row438.ts⟩,⟨37,⟨1,2,4,32,8,16,64⟩,row424.ts⟩,⟨38,⟨1,2,8,4,32,16,64⟩,row438.ts⟩,⟨67,⟨1,2,4,8,16,32,64⟩,row456.ts⟩,⟨69,⟨1,2,4,8,16,32,64⟩,row457.ts⟩,⟨73,⟨1,2,8,4,32,16,64⟩,row457.ts⟩,⟨81,⟨1,2,16,4,32,8,64⟩,row457.ts⟩,⟨97,⟨1,2,32,8,16,4,64⟩,row457.ts⟩]
theorem orbit318 : orbit row318.ts edges318 = true := by decide +kernel
theorem good318 : Good row318.ts := close _ _ valid318 orbit318 (And.intro good424 (And.intro good438 (And.intro good424 (And.intro good438 (And.intro good456 (And.intro good457 (And.intro good457 (And.intro good457 (And.intro good457 (True.intro))))))))))
def edges319 : List Edge := [⟨14,⟨1,2,4,8,16,32,64⟩,row420.ts⟩,⟨25,⟨1,2,8,4,16,32,64⟩,row425.ts⟩,⟨26,⟨1,2,4,8,16,32,64⟩,row439.ts⟩,⟨37,⟨1,2,4,8,32,16,64⟩,row425.ts⟩,⟨38,⟨1,2,8,4,32,16,64⟩,row439.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row456.ts⟩,⟨69,⟨1,2,4,8,16,64,32⟩,row448.ts⟩,⟨73,⟨1,2,8,4,32,64,16⟩,row448.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row458.ts⟩,⟨97,⟨1,2,8,4,32,16,64⟩,row458.ts⟩]
theorem orbit319 : orbit row319.ts edges319 = true := by decide +kernel
theorem good319 : Good row319.ts := close _ _ valid319 orbit319 (And.intro good420 (And.intro good425 (And.intro good439 (And.intro good425 (And.intro good439 (And.intro good456 (And.intro good448 (And.intro good448 (And.intro good458 (And.intro good458 (True.intro)))))))))))
def edges320 : List Edge := [⟨14,⟨1,2,4,8,16,32,64⟩,row421.ts⟩,⟨25,⟨1,2,8,4,16,32,64⟩,row426.ts⟩,⟨37,⟨1,4,2,8,32,16,64⟩,row425.ts⟩,⟨38,⟨1,2,8,4,32,16,64⟩,row440.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row457.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row448.ts⟩,⟨73,⟨1,2,4,8,16,32,64⟩,row459.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row460.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row461.ts⟩]
theorem orbit320 : orbit row320.ts edges320 = true := by decide +kernel
theorem good320 : Good row320.ts := close _ _ valid320 orbit320 (And.intro good421 (And.intro good426 (And.intro good425 (And.intro good440 (And.intro good457 (And.intro good448 (And.intro good459 (And.intro good460 (And.intro good461 (True.intro))))))))))
def edges321 : List Edge := [⟨25,⟨1,2,8,16,4,32,64⟩,row426.ts⟩,⟨26,⟨1,2,4,8,16,32,64⟩,row441.ts⟩,⟨37,⟨1,2,4,8,32,16,64⟩,row427.ts⟩,⟨49,⟨1,2,16,4,32,8,64⟩,row457.ts⟩,⟨67,⟨1,2,4,8,16,32,64⟩,row458.ts⟩,⟨69,⟨1,2,4,8,16,32,64⟩,row460.ts⟩,⟨73,⟨1,2,8,4,32,16,64⟩,row461.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row462.ts⟩]
theorem orbit321 : orbit row321.ts edges321 = true := by decide +kernel
theorem good321 : Good row321.ts := close _ _ valid321 orbit321 (And.intro good426 (And.intro good441 (And.intro good427 (And.intro good457 (And.intro good458 (And.intro good460 (And.intro good461 (And.intro good462 (True.intro)))))))))
def edges322 : List Edge := [⟨25,⟨1,2,4,8,16,32,64⟩,row428.ts⟩,⟨37,⟨1,2,4,32,8,16,64⟩,row448.ts⟩,⟨38,⟨1,2,4,8,16,32,64⟩,row452.ts⟩,⟨41,⟨1,2,8,4,32,16,64⟩,row458.ts⟩,⟨49,⟨1,2,16,4,32,8,64⟩,row458.ts⟩,⟨69,⟨1,2,4,64,8,16,32⟩,row448.ts⟩,⟨70,⟨1,2,4,8,16,64,32⟩,row452.ts⟩,⟨73,⟨1,2,8,4,64,16,32⟩,row458.ts⟩,⟨81,⟨1,2,16,4,64,8,32⟩,row458.ts⟩]
theorem orbit322 : orbit row322.ts edges322 = true := by decide +kernel
theorem good322 : Good row322.ts := close _ _ valid322 orbit322 (And.intro good428 (And.intro good448 (And.intro good452 (And.intro good458 (And.intro good458 (And.intro good448 (And.intro good452 (And.intro good458 (And.intro good458 (True.intro))))))))))
def edges323 : List Edge := [⟨25,⟨1,2,4,8,16,32,64⟩,row429.ts⟩,⟨37,⟨1,4,2,32,8,16,64⟩,row448.ts⟩,⟨38,⟨1,2,4,8,16,32,64⟩,row454.ts⟩,⟨41,⟨1,2,4,8,16,32,64⟩,row461.ts⟩,⟨49,⟨1,2,4,16,8,32,64⟩,row461.ts⟩,⟨67,⟨1,2,4,64,8,16,32⟩,row448.ts⟩,⟨70,⟨1,4,2,8,16,64,32⟩,row454.ts⟩,⟨73,⟨1,4,2,8,16,64,32⟩,row461.ts⟩,⟨81,⟨1,4,2,16,8,64,32⟩,row461.ts⟩]
theorem orbit323 : orbit row323.ts edges323 = true := by decide +kernel
theorem good323 : Good row323.ts := close _ _ valid323 orbit323 (And.intro good429 (And.intro good448 (And.intro good454 (And.intro good461 (And.intro good461 (And.intro good448 (And.intro good454 (And.intro good461 (And.intro good461 (True.intro))))))))))
def edges324 : List Edge := [⟨14,⟨1,2,4,8,16,32,64⟩,row422.ts⟩,⟨26,⟨1,2,4,8,16,32,64⟩,row442.ts⟩,⟨37,⟨1,2,4,8,16,32,64⟩,row449.ts⟩,⟨67,⟨1,2,8,4,64,16,32⟩,row439.ts⟩,⟨69,⟨1,4,8,2,64,16,32⟩,row440.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row463.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row464.ts⟩]
theorem orbit324 : orbit row324.ts edges324 = true := by decide +kernel
theorem good324 : Good row324.ts := close _ _ valid324 orbit324 (And.intro good422 (And.intro good442 (And.intro good449 (And.intro good439 (And.intro good440 (And.intro good463 (And.intro good464 (True.intro))))))))
def edges325 : List Edge := [⟨37,⟨1,2,4,32,8,16,64⟩,row449.ts⟩,⟨38,⟨1,2,4,8,16,32,64⟩,row455.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row452.ts⟩,⟨69,⟨1,4,2,8,16,64,32⟩,row454.ts⟩,⟨73,⟨1,2,4,8,16,32,64⟩,row464.ts⟩,⟨81,⟨1,2,4,16,8,32,64⟩,row464.ts⟩]
theorem orbit325 : orbit row325.ts edges325 = true := by decide +kernel
theorem good325 : Good row325.ts := close _ _ valid325 orbit325 (And.intro good449 (And.intro good455 (And.intro good452 (And.intro good454 (And.intro good464 (And.intro good464 (True.intro)))))))
def edges326 : List Edge := [⟨25,⟨1,8,16,2,4,64,32⟩,row426.ts⟩,⟨26,⟨1,2,4,8,16,32,64⟩,row443.ts⟩,⟨37,⟨1,2,4,8,16,32,64⟩,row450.ts⟩,⟨41,⟨1,2,8,4,32,16,64⟩,row461.ts⟩,⟨49,⟨1,2,16,4,32,8,64⟩,row461.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row456.ts⟩,⟨69,⟨1,4,2,8,16,64,32⟩,row457.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row463.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row465.ts⟩]
theorem orbit326 : orbit row326.ts edges326 = true := by decide +kernel
theorem good326 : Good row326.ts := close _ _ valid326 orbit326 (And.intro good426 (And.intro good443 (And.intro good450 (And.intro good461 (And.intro good461 (And.intro good456 (And.intro good457 (And.intro good463 (And.intro good465 (True.intro))))))))))
def edges327 : List Edge := [⟨25,⟨1,2,8,4,16,32,64⟩,row429.ts⟩,⟨37,⟨1,2,4,8,32,16,64⟩,row450.ts⟩,⟨41,⟨1,2,8,4,32,16,64⟩,row460.ts⟩,⟨49,⟨1,2,4,16,8,32,64⟩,row462.ts⟩,⟨67,⟨1,2,8,4,64,16,32⟩,row458.ts⟩,⟨69,⟨1,4,2,8,16,64,32⟩,row461.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row464.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row465.ts⟩]
theorem orbit327 : orbit row327.ts edges327 = true := by decide +kernel
theorem good327 : Good row327.ts := close _ _ valid327 orbit327 (And.intro good429 (And.intro good450 (And.intro good460 (And.intro good462 (And.intro good458 (And.intro good461 (And.intro good464 (And.intro good465 (True.intro)))))))))
def edges328 : List Edge := [⟨26,⟨1,2,4,8,16,32,64⟩,row444.ts⟩,⟨28,⟨1,4,2,8,16,32,64⟩,row444.ts⟩,⟨35,⟨1,2,8,4,32,16,64⟩,row438.ts⟩,⟨37,⟨1,4,8,2,32,16,64⟩,row438.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row463.ts⟩,⟨69,⟨1,4,2,8,16,64,32⟩,row463.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row466.ts⟩]
theorem orbit328 : orbit row328.ts edges328 = true := by decide +kernel
theorem good328 : Good row328.ts := close _ _ valid328 orbit328 (And.intro good444 (And.intro good444 (And.intro good438 (And.intro good438 (And.intro good463 (And.intro good463 (And.intro good466 (True.intro))))))))
def edges329 : List Edge := [⟨35,⟨1,2,8,4,32,16,64⟩,row441.ts⟩,⟨37,⟨1,4,8,2,32,16,64⟩,row441.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row466.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row464.ts⟩,⟨69,⟨1,4,2,8,16,64,32⟩,row464.ts⟩]
theorem orbit329 : orbit row329.ts edges329 = true := by decide +kernel
theorem good329 : Good row329.ts := close _ _ valid329 orbit329 (And.intro good441 (And.intro good441 (And.intro good466 (And.intro good464 (And.intro good464 (True.intro))))))
def edges330 : List Edge := [⟨35,⟨1,2,4,8,16,32,64⟩,row455.ts⟩,⟨37,⟨1,4,2,8,16,32,64⟩,row455.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row455.ts⟩,⟨69,⟨1,4,2,8,16,64,32⟩,row455.ts⟩]
theorem orbit330 : orbit row330.ts edges330 = true := by decide +kernel
theorem good330 : Good row330.ts := close _ _ valid330 orbit330 (And.intro good455 (And.intro good455 (And.intro good455 (And.intro good455 (True.intro)))))
def edges331 : List Edge := [⟨25,⟨1,8,16,2,4,32,64⟩,row425.ts⟩,⟨26,⟨1,2,4,8,16,32,64⟩,row445.ts⟩,⟨28,⟨1,4,2,8,16,32,64⟩,row445.ts⟩,⟨35,⟨1,2,8,4,32,16,64⟩,row457.ts⟩,⟨37,⟨1,4,8,2,32,16,64⟩,row457.ts⟩,⟨67,⟨1,2,8,4,64,16,32⟩,row461.ts⟩,⟨69,⟨1,4,8,2,64,16,32⟩,row461.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row467.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row468.ts⟩]
theorem orbit331 : orbit row331.ts edges331 = true := by decide +kernel
theorem good331 : Good row331.ts := close _ _ valid331 orbit331 (And.intro good425 (And.intro good445 (And.intro good445 (And.intro good457 (And.intro good457 (And.intro good461 (And.intro good461 (And.intro good467 (And.intro good468 (True.intro))))))))))
def edges332 : List Edge := [⟨25,⟨1,8,16,2,4,32,64⟩,row427.ts⟩,⟨35,⟨1,2,32,8,16,4,64⟩,row457.ts⟩,⟨37,⟨1,4,32,8,16,2,64⟩,row457.ts⟩,⟨38,⟨1,2,4,8,16,32,64⟩,row466.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row465.ts⟩,⟨69,⟨1,4,2,8,16,64,32⟩,row465.ts⟩,⟨73,⟨1,2,4,8,16,32,64⟩,row468.ts⟩,⟨81,⟨1,2,4,16,8,32,64⟩,row468.ts⟩]
theorem orbit332 : orbit row332.ts edges332 = true := by decide +kernel
theorem good332 : Good row332.ts := close _ _ valid332 orbit332 (And.intro good427 (And.intro good457 (And.intro good457 (And.intro good466 (And.intro good465 (And.intro good465 (And.intro good468 (And.intro good468 (True.intro)))))))))
def edges333 : List Edge := [⟨25,⟨1,8,2,4,16,32,64⟩,row428.ts⟩,⟨35,⟨1,2,8,4,32,16,64⟩,row460.ts⟩,⟨37,⟨1,4,8,2,32,16,64⟩,row460.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row468.ts⟩,⟨67,⟨1,2,8,4,64,16,32⟩,row460.ts⟩,⟨69,⟨1,4,8,2,64,16,32⟩,row460.ts⟩,⟨81,⟨1,2,4,8,16,64,32⟩,row468.ts⟩]
theorem orbit333 : orbit row333.ts edges333 = true := by decide +kernel
theorem good333 : Good row333.ts := close _ _ valid333 orbit333 (And.intro good428 (And.intro good460 (And.intro good460 (And.intro good468 (And.intro good460 (And.intro good460 (And.intro good468 (True.intro))))))))
def edges334 : List Edge := [⟨25,⟨1,8,16,2,4,32,64⟩,row429.ts⟩,⟨35,⟨1,2,4,8,16,32,64⟩,row462.ts⟩,⟨37,⟨1,4,2,8,16,32,64⟩,row462.ts⟩,⟨49,⟨1,2,4,16,8,32,64⟩,row468.ts⟩,⟨67,⟨1,2,4,16,8,64,32⟩,row462.ts⟩,⟨69,⟨1,4,2,16,8,64,32⟩,row462.ts⟩,⟨73,⟨1,2,4,8,16,64,32⟩,row468.ts⟩]
theorem orbit334 : orbit row334.ts edges334 = true := by decide +kernel
theorem good334 : Good row334.ts := close _ _ valid334 orbit334 (And.intro good429 (And.intro good462 (And.intro good462 (And.intro good468 (And.intro good462 (And.intro good462 (And.intro good468 (True.intro))))))))
def edges335 : List Edge := [⟨14,⟨2,4,1,8,16,32,64⟩,row410.ts⟩,⟨21,⟨1,4,2,16,8,32,64⟩,row410.ts⟩,⟨42,⟨1,2,4,8,16,32,64⟩,row469.ts⟩,⟨49,⟨2,1,4,16,8,32,64⟩,row469.ts⟩,⟨69,⟨1,2,4,8,16,32,64⟩,row470.ts⟩,⟨70,⟨2,1,4,16,8,32,64⟩,row470.ts⟩]
theorem orbit335 : orbit row335.ts edges335 = true := by decide +kernel
theorem good335 : Good row335.ts := close _ _ valid335 orbit335 (And.intro good410 (And.intro good410 (And.intro good469 (And.intro good469 (And.intro good470 (And.intro good470 (True.intro)))))))
def edges336 : List Edge := [⟨14,⟨2,4,1,8,16,32,64⟩,row413.ts⟩,⟨25,⟨1,2,8,4,16,32,64⟩,row430.ts⟩,⟨38,⟨1,2,4,8,16,32,64⟩,row469.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row471.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row472.ts⟩]
theorem orbit336 : orbit row336.ts edges336 = true := by decide +kernel
theorem good336 : Good row336.ts := close _ _ valid336 orbit336 (And.intro good413 (And.intro good430 (And.intro good469 (And.intro good471 (And.intro good472 (True.intro))))))
def edges337 : List Edge := [⟨21,⟨4,1,16,2,8,32,64⟩,row410.ts⟩,⟨25,⟨1,2,8,4,16,32,64⟩,row432.ts⟩,⟨38,⟨2,1,4,16,8,32,64⟩,row469.ts⟩,⟨42,⟨1,2,4,8,16,32,64⟩,row471.ts⟩,⟨69,⟨1,2,4,8,16,32,64⟩,row473.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row474.ts⟩]
theorem orbit337 : orbit row337.ts edges337 = true := by decide +kernel
theorem good337 : Good row337.ts := close _ _ valid337 orbit337 (And.intro good410 (And.intro good432 (And.intro good469 (And.intro good471 (And.intro good473 (And.intro good474 (True.intro)))))))
def edges338 : List Edge := [⟨14,⟨2,4,1,8,16,32,64⟩,row414.ts⟩,⟨21,⟨1,4,2,16,8,32,64⟩,row411.ts⟩,⟨25,⟨1,2,8,4,16,32,64⟩,row433.ts⟩,⟨38,⟨1,2,4,8,16,32,64⟩,row470.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row473.ts⟩,⟨70,⟨1,2,4,8,16,64,32⟩,row470.ts⟩,⟨81,⟨1,2,4,8,16,64,32⟩,row473.ts⟩]
theorem orbit338 : orbit row338.ts edges338 = true := by decide +kernel
theorem good338 : Good row338.ts := close _ _ valid338 orbit338 (And.intro good414 (And.intro good411 (And.intro good433 (And.intro good470 (And.intro good473 (And.intro good470 (And.intro good473 (True.intro))))))))
def edges339 : List Edge := [⟨14,⟨2,4,1,8,16,64,32⟩,row412.ts⟩,⟨21,⟨1,4,2,16,8,32,64⟩,row412.ts⟩,⟨38,⟨2,1,4,16,8,32,64⟩,row470.ts⟩,⟨42,⟨1,2,4,8,16,32,64⟩,row472.ts⟩,⟨69,⟨1,2,4,8,16,64,32⟩,row470.ts⟩,⟨81,⟨2,1,4,16,8,64,32⟩,row472.ts⟩]
theorem orbit339 : orbit row339.ts edges339 = true := by decide +kernel
theorem good339 : Good row339.ts := close _ _ valid339 orbit339 (And.intro good412 (And.intro good412 (And.intro good470 (And.intro good472 (And.intro good470 (And.intro good472 (True.intro)))))))
def edges340 : List Edge := [⟨21,⟨4,1,16,2,8,32,64⟩,row412.ts⟩,⟨25,⟨1,2,8,4,16,32,64⟩,row434.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row474.ts⟩,⟨69,⟨1,2,4,8,16,64,32⟩,row473.ts⟩,⟨70,⟨2,1,4,16,8,64,32⟩,row472.ts⟩]
theorem orbit340 : orbit row340.ts edges340 = true := by decide +kernel
theorem good340 : Good row340.ts := close _ _ valid340 orbit340 (And.intro good412 (And.intro good434 (And.intro good474 (And.intro good473 (And.intro good472 (True.intro))))))
def edges341 : List Edge := [⟨25,⟨1,2,8,16,4,32,64⟩,row430.ts⟩,⟨26,⟨2,1,16,8,4,32,64⟩,row430.ts⟩,⟨37,⟨1,2,4,8,16,32,64⟩,row471.ts⟩,⟨38,⟨2,1,4,16,8,32,64⟩,row471.ts⟩]
theorem orbit341 : orbit row341.ts edges341 = true := by decide +kernel
theorem good341 : Good row341.ts := close _ _ valid341 orbit341 (And.intro good430 (And.intro good430 (And.intro good471 (And.intro good471 (True.intro)))))
def edges342 : List Edge := [⟨14,⟨4,2,8,1,16,32,64⟩,row414.ts⟩,⟨25,⟨1,2,8,4,16,32,64⟩,row431.ts⟩,⟨26,⟨2,1,16,8,4,32,64⟩,row433.ts⟩,⟨38,⟨2,1,4,16,8,32,64⟩,row474.ts⟩,⟨70,⟨2,1,4,16,8,64,32⟩,row474.ts⟩]
theorem orbit342 : orbit row342.ts edges342 = true := by decide +kernel
theorem good342 : Good row342.ts := close _ _ valid342 orbit342 (And.intro good414 (And.intro good431 (And.intro good433 (And.intro good474 (And.intro good474 (True.intro))))))
def edges343 : List Edge := [⟨25,⟨1,2,8,16,4,32,64⟩,row435.ts⟩,⟨26,⟨2,1,8,16,32,4,64⟩,row435.ts⟩,⟨37,⟨1,2,4,32,8,16,64⟩,row435.ts⟩,⟨38,⟨2,1,4,32,16,8,64⟩,row435.ts⟩,⟨67,⟨1,2,4,8,16,32,64⟩,row475.ts⟩]
theorem orbit343 : orbit row343.ts edges343 = true := by decide +kernel
theorem good343 : Good row343.ts := close _ _ valid343 orbit343 (And.intro good435 (And.intro good435 (And.intro good435 (And.intro good435 (And.intro good475 (True.intro))))))
def edges344 : List Edge := [⟨14,⟨2,1,4,8,16,32,64⟩,row420.ts⟩,⟨25,⟨1,2,8,4,16,32,64⟩,row436.ts⟩,⟨26,⟨2,1,16,8,4,32,64⟩,row439.ts⟩,⟨37,⟨1,2,4,8,32,16,64⟩,row436.ts⟩,⟨38,⟨2,1,32,4,8,16,64⟩,row439.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row475.ts⟩,⟨70,⟨2,1,4,16,64,8,32⟩,row452.ts⟩,⟨74,⟨2,1,8,32,64,4,16⟩,row452.ts⟩]
theorem orbit344 : orbit row344.ts edges344 = true := by decide +kernel
theorem good344 : Good row344.ts := close _ _ valid344 orbit344 (And.intro good420 (And.intro good436 (And.intro good439 (And.intro good436 (And.intro good439 (And.intro good475 (And.intro good452 (And.intro good452 (True.intro)))))))))
def edges345 : List Edge := [⟨14,⟨2,1,4,8,16,32,64⟩,row421.ts⟩,⟨26,⟨2,1,16,8,4,32,64⟩,row441.ts⟩,⟨37,⟨1,2,4,8,32,16,64⟩,row437.ts⟩,⟨38,⟨2,1,32,4,8,16,64⟩,row440.ts⟩,⟨67,⟨2,1,4,16,64,8,32⟩,row452.ts⟩,⟨74,⟨1,2,4,8,16,32,64⟩,row476.ts⟩]
theorem orbit345 : orbit row345.ts edges345 = true := by decide +kernel
theorem good345 : Good row345.ts := close _ _ valid345 orbit345 (And.intro good421 (And.intro good441 (And.intro good437 (And.intro good440 (And.intro good452 (And.intro good476 (True.intro)))))))
def edges346 : List Edge := [⟨14,⟨2,4,1,8,16,64,32⟩,row419.ts⟩,⟨21,⟨1,4,2,16,8,64,32⟩,row419.ts⟩,⟨37,⟨1,2,4,8,32,16,64⟩,row453.ts⟩,⟨38,⟨2,1,4,16,32,8,64⟩,row453.ts⟩,⟨67,⟨1,2,4,64,8,16,32⟩,row418.ts⟩,⟨74,⟨1,4,2,8,64,16,32⟩,row470.ts⟩,⟨81,⟨2,4,1,16,64,8,32⟩,row470.ts⟩]
theorem orbit346 : orbit row346.ts edges346 = true := by decide +kernel
theorem good346 : Good row346.ts := close _ _ valid346 orbit346 (And.intro good419 (And.intro good419 (And.intro good453 (And.intro good453 (And.intro good418 (And.intro good470 (And.intro good470 (True.intro))))))))
def edges347 : List Edge := [⟨14,⟨2,1,4,8,16,32,64⟩,row422.ts⟩,⟨25,⟨1,2,8,4,16,32,64⟩,row442.ts⟩,⟨38,⟨2,1,4,16,32,8,64⟩,row455.ts⟩,⟨67,⟨1,2,4,8,64,16,32⟩,row436.ts⟩,⟨70,⟨1,4,2,8,64,16,32⟩,row470.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row477.ts⟩]
theorem orbit347 : orbit row347.ts edges347 = true := by decide +kernel
theorem good347 : Good row347.ts := close _ _ valid347 orbit347 (And.intro good422 (And.intro good442 (And.intro good455 (And.intro good436 (And.intro good470 (And.intro good477 (True.intro)))))))
def edges348 : List Edge := [⟨21,⟨1,4,2,16,8,64,32⟩,row421.ts⟩,⟨25,⟨1,2,8,4,16,32,64⟩,row443.ts⟩,⟨37,⟨1,2,4,8,32,16,64⟩,row454.ts⟩,⟨49,⟨2,1,4,16,8,32,64⟩,row476.ts⟩,⟨67,⟨1,2,64,4,16,8,32⟩,row439.ts⟩,⟨70,⟨2,4,1,16,64,8,32⟩,row470.ts⟩,⟨74,⟨1,2,4,8,16,32,64⟩,row477.ts⟩]
theorem orbit348 : orbit row348.ts edges348 = true := by decide +kernel
theorem good348 : Good row348.ts := close _ _ valid348 orbit348 (And.intro good421 (And.intro good443 (And.intro good454 (And.intro good476 (And.intro good439 (And.intro good470 (And.intro good477 (True.intro))))))))
def edges349 : List Edge := [⟨25,⟨1,2,8,16,4,32,64⟩,row442.ts⟩,⟨26,⟨2,1,16,8,4,32,64⟩,row442.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row475.ts⟩,⟨69,⟨1,2,4,8,16,32,64⟩,row477.ts⟩,⟨70,⟨2,1,4,16,8,32,64⟩,row477.ts⟩]
theorem orbit349 : orbit row349.ts edges349 = true := by decide +kernel
theorem good349 : Good row349.ts := close _ _ valid349 orbit349 (And.intro good442 (And.intro good442 (And.intro good475 (And.intro good477 (And.intro good477 (True.intro))))))
def edges350 : List Edge := [⟨25,⟨1,2,8,4,16,32,64⟩,row444.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row471.ts⟩,⟨35,⟨1,2,4,32,8,16,64⟩,row435.ts⟩,⟨38,⟨4,1,2,32,8,16,64⟩,row469.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row477.ts⟩]
theorem orbit350 : orbit row350.ts edges350 = true := by decide +kernel
theorem good350 : Good row350.ts := close _ _ valid350 orbit350 (And.intro good444 (And.intro good471 (And.intro good435 (And.intro good469 (And.intro good477 (True.intro))))))
def edges351 : List Edge := [⟨14,⟨2,4,1,8,16,64,32⟩,row422.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row472.ts⟩,⟨35,⟨1,2,4,8,32,16,64⟩,row437.ts⟩,⟨38,⟨4,1,2,32,8,16,64⟩,row470.ts⟩,⟨67,⟨2,1,4,16,64,8,32⟩,row455.ts⟩]
theorem orbit351 : orbit row351.ts edges351 = true := by decide +kernel
theorem good351 : Good row351.ts := close _ _ valid351 orbit351 (And.intro good422 (And.intro good472 (And.intro good437 (And.intro good470 (And.intro good455 (True.intro))))))
def edges352 : List Edge := [⟨21,⟨1,4,2,16,8,32,64⟩,row420.ts⟩,⟨25,⟨1,2,8,4,16,32,64⟩,row445.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row473.ts⟩,⟨35,⟨1,2,32,4,16,8,64⟩,row440.ts⟩,⟨38,⟨4,2,1,32,16,8,64⟩,row470.ts⟩,⟨67,⟨1,2,4,8,64,16,32⟩,row454.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row478.ts⟩]
theorem orbit352 : orbit row352.ts edges352 = true := by decide +kernel
theorem good352 : Good row352.ts := close _ _ valid352 orbit352 (And.intro good420 (And.intro good445 (And.intro good473 (And.intro good440 (And.intro good470 (And.intro good454 (And.intro good478 (True.intro))))))))
def edges353 : List Edge := [⟨21,⟨1,4,16,2,32,8,64⟩,row421.ts⟩,⟨25,⟨1,2,8,16,4,32,64⟩,row445.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row474.ts⟩,⟨35,⟨1,2,32,4,16,8,64⟩,row441.ts⟩,⟨67,⟨2,1,4,16,8,64,32⟩,row476.ts⟩,⟨69,⟨1,2,4,8,16,32,64⟩,row478.ts⟩]
theorem orbit353 : orbit row353.ts edges353 = true := by decide +kernel
theorem good353 : Good row353.ts := close _ _ valid353 orbit353 (And.intro good421 (And.intro good445 (And.intro good474 (And.intro good441 (And.intro good476 (And.intro good478 (True.intro)))))))
def edges354 : List Edge := [⟨22,⟨1,2,4,8,16,32,64⟩,row471.ts⟩,⟨25,⟨1,8,2,4,16,32,64⟩,row444.ts⟩,⟨38,⟨1,4,2,8,32,16,64⟩,row471.ts⟩,⟨41,⟨1,8,4,2,32,16,64⟩,row444.ts⟩,⟨73,⟨1,2,4,8,16,32,64⟩,row479.ts⟩]
theorem orbit354 : orbit row354.ts edges354 = true := by decide +kernel
theorem good354 : Good row354.ts := close _ _ valid354 orbit354 (And.intro good471 (And.intro good444 (And.intro good471 (And.intro good444 (And.intro good479 (True.intro))))))
def edges355 : List Edge := [⟨14,⟨1,2,4,8,16,32,64⟩,row423.ts⟩,⟨22,⟨1,2,4,8,16,32,64⟩,row472.ts⟩,⟨38,⟨1,4,2,8,32,16,64⟩,row472.ts⟩,⟨73,⟨1,2,4,8,16,32,64⟩,row480.ts⟩]
theorem orbit355 : orbit row355.ts edges355 = true := by decide +kernel
theorem good355 : Good row355.ts := close _ _ valid355 orbit355 (And.intro good423 (And.intro good472 (And.intro good472 (And.intro good480 (True.intro)))))
def edges356 : List Edge := [⟨14,⟨2,1,8,4,16,32,64⟩,row423.ts⟩,⟨25,⟨1,8,2,4,16,64,32⟩,row442.ts⟩,⟨41,⟨1,8,4,2,32,64,16⟩,row442.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row479.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row480.ts⟩]
theorem orbit356 : orbit row356.ts edges356 = true := by decide +kernel
theorem good356 : Good row356.ts := close _ _ valid356 orbit356 (And.intro good423 (And.intro good442 (And.intro good442 (And.intro good479 (And.intro good480 (True.intro))))))
def edges357 : List Edge := [⟨21,⟨1,4,2,16,8,32,64⟩,row439.ts⟩,⟨22,⟨1,2,4,8,16,32,64⟩,row473.ts⟩,⟨25,⟨1,8,2,4,16,32,64⟩,row445.ts⟩,⟨38,⟨1,4,2,8,32,64,16⟩,row477.ts⟩,⟨41,⟨1,4,8,2,32,64,16⟩,row463.ts⟩,⟨73,⟨1,4,8,2,64,32,16⟩,row464.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row481.ts⟩]
theorem orbit357 : orbit row357.ts edges357 = true := by decide +kernel
theorem good357 : Good row357.ts := close _ _ valid357 orbit357 (And.intro good439 (And.intro good473 (And.intro good445 (And.intro good477 (And.intro good463 (And.intro good464 (And.intro good481 (True.intro))))))))
def edges358 : List Edge := [⟨21,⟨1,4,2,16,8,32,64⟩,row441.ts⟩,⟨25,⟨1,8,2,4,16,64,32⟩,row443.ts⟩,⟨41,⟨1,8,4,2,32,64,16⟩,row463.ts⟩,⟨42,⟨1,2,4,8,16,32,64⟩,row479.ts⟩,⟨69,⟨1,4,8,2,64,32,16⟩,row464.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row482.ts⟩]
theorem orbit358 : orbit row358.ts edges358 = true := by decide +kernel
theorem good358 : Good row358.ts := close _ _ valid358 orbit358 (And.intro good441 (And.intro good443 (And.intro good463 (And.intro good479 (And.intro good464 (And.intro good482 (True.intro)))))))
def edges359 : List Edge := [⟨21,⟨1,4,2,16,8,32,64⟩,row440.ts⟩,⟨22,⟨1,2,4,8,16,32,64⟩,row474.ts⟩,⟨25,⟨1,8,2,16,4,32,64⟩,row445.ts⟩,⟨41,⟨1,4,8,2,32,16,64⟩,row466.ts⟩,⟨69,⟨1,2,4,8,16,32,64⟩,row481.ts⟩,⟨73,⟨1,2,4,8,16,32,64⟩,row482.ts⟩]
theorem orbit359 : orbit row359.ts edges359 = true := by decide +kernel
theorem good359 : Good row359.ts := close _ _ valid359 orbit359 (And.intro good440 (And.intro good474 (And.intro good445 (And.intro good466 (And.intro good481 (And.intro good482 (True.intro)))))))
def edges360 : List Edge := [⟨21,⟨1,4,2,16,8,32,64⟩,row442.ts⟩,⟨22,⟨2,1,4,16,8,64,32⟩,row472.ts⟩,⟨69,⟨1,4,2,8,64,32,16⟩,row477.ts⟩,⟨73,⟨1,2,8,4,16,64,32⟩,row479.ts⟩]
theorem orbit360 : orbit row360.ts edges360 = true := by decide +kernel
theorem good360 : Good row360.ts := close _ _ valid360 orbit360 (And.intro good442 (And.intro good472 (And.intro good477 (And.intro good479 (True.intro)))))
def edges361 : List Edge := [⟨22,⟨2,1,4,16,8,32,64⟩,row471.ts⟩,⟨26,⟨2,1,8,16,4,32,64⟩,row471.ts⟩,⟨37,⟨1,4,2,8,32,16,64⟩,row471.ts⟩,⟨41,⟨1,8,2,4,32,16,64⟩,row471.ts⟩]
theorem orbit361 : orbit row361.ts edges361 = true := by decide +kernel
theorem good361 : Good row361.ts := close _ _ valid361 orbit361 (And.intro good471 (And.intro good471 (And.intro good471 (And.intro good471 (True.intro)))))
def edges362 : List Edge := [⟨14,⟨2,4,8,1,32,64,16⟩,row422.ts⟩,⟨22,⟨2,1,4,16,8,32,64⟩,row473.ts⟩,⟨26,⟨2,1,8,16,4,32,64⟩,row474.ts⟩,⟨37,⟨1,4,2,8,32,16,64⟩,row472.ts⟩,⟨74,⟨1,2,4,8,16,32,64⟩,row483.ts⟩]
theorem orbit362 : orbit row362.ts edges362 = true := by decide +kernel
theorem good362 : Good row362.ts := close _ _ valid362 orbit362 (And.intro good422 (And.intro good473 (And.intro good474 (And.intro good472 (And.intro good483 (True.intro))))))
def edges363 : List Edge := [⟨21,⟨1,2,4,16,8,32,64⟩,row459.ts⟩,⟨22,⟨2,1,4,16,8,32,64⟩,row476.ts⟩,⟨25,⟨1,2,16,8,32,4,64⟩,row461.ts⟩,⟨37,⟨1,2,4,32,8,16,64⟩,row461.ts⟩,⟨41,⟨1,2,8,32,4,16,64⟩,row462.ts⟩,⟨67,⟨1,2,64,4,16,8,32⟩,row458.ts⟩,⟨73,⟨1,4,8,2,64,16,32⟩,row468.ts⟩,⟨97,⟨1,16,32,2,64,4,8⟩,row468.ts⟩]
theorem orbit363 : orbit row363.ts edges363 = true := by decide +kernel
theorem good363 : Good row363.ts := close _ _ valid363 orbit363 (And.intro good459 (And.intro good476 (And.intro good461 (And.intro good461 (And.intro good462 (And.intro good458 (And.intro good468 (And.intro good468 (True.intro)))))))))
def edges364 : List Edge := [⟨21,⟨1,4,2,16,8,64,32⟩,row461.ts⟩,⟨25,⟨1,2,8,4,16,32,64⟩,row465.ts⟩,⟨37,⟨1,4,2,32,8,64,16⟩,row461.ts⟩,⟨41,⟨1,2,8,4,32,16,64⟩,row465.ts⟩,⟨49,⟨1,16,32,2,64,4,8⟩,row468.ts⟩,⟨67,⟨1,2,64,4,16,32,8⟩,row448.ts⟩,⟨70,⟨1,4,2,8,64,16,32⟩,row478.ts⟩,⟨73,⟨1,4,8,2,64,16,32⟩,row467.ts⟩,⟨74,⟨1,4,2,8,64,16,32⟩,row481.ts⟩]
theorem orbit364 : orbit row364.ts edges364 = true := by decide +kernel
theorem good364 : Good row364.ts := close _ _ valid364 orbit364 (And.intro good461 (And.intro good465 (And.intro good461 (And.intro good465 (And.intro good468 (And.intro good448 (And.intro good478 (And.intro good467 (And.intro good481 (True.intro))))))))))
def edges365 : List Edge := [⟨22,⟨2,1,4,16,8,32,64⟩,row477.ts⟩,⟨26,⟨2,1,8,16,4,32,64⟩,row477.ts⟩,⟨67,⟨2,1,64,4,8,16,32⟩,row436.ts⟩,⟨69,⟨1,4,2,8,64,16,32⟩,row473.ts⟩,⟨73,⟨1,8,2,4,64,16,32⟩,row473.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row484.ts⟩]
theorem orbit365 : orbit row365.ts edges365 = true := by decide +kernel
theorem good365 : Good row365.ts := close _ _ valid365 orbit365 (And.intro good477 (And.intro good477 (And.intro good436 (And.intro good473 (And.intro good473 (And.intro good484 (True.intro)))))))
def edges366 : List Edge := [⟨21,⟨1,2,4,16,8,32,64⟩,row464.ts⟩,⟨37,⟨1,2,4,32,8,16,64⟩,row464.ts⟩,⟨67,⟨1,2,64,16,32,4,8⟩,row452.ts⟩,⟨69,⟨1,4,2,8,64,16,32⟩,row478.ts⟩,⟨73,⟨1,8,2,4,64,16,32⟩,row481.ts⟩,⟨74,⟨1,2,4,8,16,32,64⟩,row484.ts⟩]
theorem orbit366 : orbit row366.ts edges366 = true := by decide +kernel
theorem good366 : Good row366.ts := close _ _ valid366 orbit366 (And.intro good464 (And.intro good464 (And.intro good452 (And.intro good478 (And.intro good481 (And.intro good484 (True.intro)))))))
def edges367 : List Edge := [⟨21,⟨1,4,16,2,32,8,64⟩,row461.ts⟩,⟨25,⟨1,8,16,2,64,4,32⟩,row461.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row482.ts⟩,⟨35,⟨1,2,4,32,8,16,64⟩,row462.ts⟩,⟨41,⟨1,8,4,2,32,64,16⟩,row465.ts⟩,⟨67,⟨1,2,8,64,4,16,32⟩,row462.ts⟩,⟨69,⟨1,4,8,2,64,32,16⟩,row465.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row485.ts⟩]
theorem orbit367 : orbit row367.ts edges367 = true := by decide +kernel
theorem good367 : Good row367.ts := close _ _ valid367 orbit367 (And.intro good461 (And.intro good461 (And.intro good482 (And.intro good462 (And.intro good465 (And.intro good462 (And.intro good465 (And.intro good485 (True.intro)))))))))
def edges368 : List Edge := [⟨21,⟨1,4,16,2,32,8,64⟩,row460.ts⟩,⟨25,⟨1,2,8,16,4,32,64⟩,row468.ts⟩,⟨35,⟨1,2,32,4,16,8,64⟩,row460.ts⟩,⟨41,⟨1,4,8,32,2,16,64⟩,row468.ts⟩,⟨67,⟨1,16,64,2,32,4,8⟩,row468.ts⟩,⟨69,⟨1,32,64,4,16,2,8⟩,row468.ts⟩,⟨73,⟨1,2,4,8,16,32,64⟩,row485.ts⟩]
theorem orbit368 : orbit row368.ts edges368 = true := by decide +kernel
theorem good368 : Good row368.ts := close _ _ valid368 orbit368 (And.intro good460 (And.intro good468 (And.intro good460 (And.intro good468 (And.intro good468 (And.intro good468 (And.intro good485 (True.intro))))))))
def edges369 : List Edge := [⟨21,⟨1,4,2,16,8,32,64⟩,row464.ts⟩,⟨35,⟨1,2,4,32,8,16,64⟩,row464.ts⟩,⟨67,⟨2,1,4,64,8,16,32⟩,row476.ts⟩,⟨69,⟨4,1,2,64,8,32,16⟩,row476.ts⟩,⟨73,⟨1,8,2,4,64,16,32⟩,row482.ts⟩]
theorem orbit369 : orbit row369.ts edges369 = true := by decide +kernel
theorem good369 : Good row369.ts := close _ _ valid369 orbit369 (And.intro good464 (And.intro good464 (And.intro good476 (And.intro good476 (And.intro good482 (True.intro))))))
def edges370 : List Edge := [⟨35,⟨2,1,32,4,8,16,64⟩,row437.ts⟩,⟨37,⟨1,4,2,8,32,16,64⟩,row474.ts⟩,⟨41,⟨1,8,2,4,32,16,64⟩,row474.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row484.ts⟩]
theorem orbit370 : orbit row370.ts edges370 = true := by decide +kernel
theorem good370 : Good row370.ts := close _ _ valid370 orbit370 (And.intro good437 (And.intro good474 (And.intro good474 (And.intro good484 (True.intro)))))
def edges371 : List Edge := [⟨14,⟨2,4,8,1,32,64,16⟩,row417.ts⟩,⟨22,⟨2,1,4,16,8,32,64⟩,row478.ts⟩,⟨26,⟨2,1,8,16,4,32,64⟩,row478.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row483.ts⟩,⟨35,⟨2,1,32,4,8,16,64⟩,row443.ts⟩,⟨67,⟨2,1,64,4,8,16,32⟩,row443.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row486.ts⟩]
theorem orbit371 : orbit row371.ts edges371 = true := by decide +kernel
theorem good371 : Good row371.ts := close _ _ valid371 orbit371 (And.intro good417 (And.intro good478 (And.intro good478 (And.intro good483 (And.intro good443 (And.intro good443 (And.intro good486 (True.intro))))))))
def edges372 : List Edge := [⟨35,⟨2,1,32,4,8,16,64⟩,row442.ts⟩,⟨37,⟨4,1,2,32,8,64,16⟩,row472.ts⟩,⟨67,⟨2,1,4,64,8,16,32⟩,row477.ts⟩,⟨74,⟨1,2,4,8,16,32,64⟩,row486.ts⟩]
theorem orbit372 : orbit row372.ts edges372 = true := by decide +kernel
theorem good372 : Good row372.ts := close _ _ valid372 orbit372 (And.intro good442 (And.intro good472 (And.intro good477 (And.intro good486 (True.intro)))))
def edges373 : List Edge := [⟨14,⟨2,4,8,1,16,32,64⟩,row403.ts⟩,⟨19,⟨2,1,16,4,8,32,64⟩,row432.ts⟩,⟨44,⟨1,2,4,8,16,32,64⟩,row487.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row488.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row489.ts⟩,⟨74,⟨1,2,8,4,16,32,64⟩,row489.ts⟩,⟨76,⟨1,2,4,8,16,32,64⟩,row490.ts⟩]
theorem orbit373 : orbit row373.ts edges373 = true := by decide +kernel
theorem good373 : Good row373.ts := close _ _ valid373 orbit373 (And.intro good403 (And.intro good432 (And.intro good487 (And.intro good488 (And.intro good489 (And.intro good489 (And.intro good490 (True.intro))))))))
def edges374 : List Edge := [⟨19,⟨2,1,16,4,8,32,64⟩,row430.ts⟩,⟨21,⟨4,1,16,2,8,32,64⟩,row430.ts⟩,⟨42,⟨1,2,4,8,16,32,64⟩,row488.ts⟩,⟨44,⟨1,4,2,8,16,32,64⟩,row488.ts⟩]
theorem orbit374 : orbit row374.ts edges374 = true := by decide +kernel
theorem good374 : Good row374.ts := close _ _ valid374 orbit374 (And.intro good430 (And.intro good430 (And.intro good488 (And.intro good488 (True.intro)))))
def edges375 : List Edge := [⟨14,⟨2,4,8,1,16,32,64⟩,row404.ts⟩,⟨19,⟨2,1,16,4,8,32,64⟩,row433.ts⟩,⟨21,⟨4,1,16,2,8,32,64⟩,row433.ts⟩,⟨42,⟨1,2,4,8,16,32,64⟩,row489.ts⟩,⟨44,⟨1,4,2,8,16,32,64⟩,row489.ts⟩,⟨74,⟨1,2,4,8,16,64,32⟩,row489.ts⟩,⟨76,⟨1,4,2,8,16,64,32⟩,row489.ts⟩]
theorem orbit375 : orbit row375.ts edges375 = true := by decide +kernel
theorem good375 : Good row375.ts := close _ _ valid375 orbit375 (And.intro good404 (And.intro good433 (And.intro good433 (And.intro good489 (And.intro good489 (And.intro good489 (And.intro good489 (True.intro))))))))
def edges376 : List Edge := [⟨14,⟨2,4,8,1,16,32,64⟩,row405.ts⟩,⟨19,⟨2,1,16,4,8,32,64⟩,row434.ts⟩,⟨42,⟨1,2,8,4,16,32,64⟩,row489.ts⟩,⟨44,⟨1,4,2,8,16,32,64⟩,row490.ts⟩,⟨70,⟨1,2,4,8,16,64,32⟩,row489.ts⟩,⟨76,⟨1,8,2,4,16,64,32⟩,row490.ts⟩]
theorem orbit376 : orbit row376.ts edges376 = true := by decide +kernel
theorem good376 : Good row376.ts := close _ _ valid376 orbit376 (And.intro good405 (And.intro good434 (And.intro good489 (And.intro good490 (And.intro good489 (And.intro good490 (True.intro)))))))
def edges377 : List Edge := [⟨19,⟨2,1,16,4,8,32,64⟩,row431.ts⟩,⟨21,⟨4,1,16,2,8,32,64⟩,row431.ts⟩,⟨25,⟨8,1,16,2,4,32,64⟩,row431.ts⟩]
theorem orbit377 : orbit row377.ts edges377 = true := by decide +kernel
theorem good377 : Good row377.ts := close _ _ valid377 orbit377 (And.intro good431 (And.intro good431 (And.intro good431 (True.intro))))
def edges378 : List Edge := [⟨19,⟨2,1,16,4,8,32,64⟩,row444.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row488.ts⟩,⟨35,⟨2,1,32,4,8,16,64⟩,row444.ts⟩,⟨44,⟨1,2,4,8,32,16,64⟩,row488.ts⟩,⟨67,⟨1,2,4,8,64,16,32⟩,row486.ts⟩]
theorem orbit378 : orbit row378.ts edges378 = true := by decide +kernel
theorem good378 : Good row378.ts := close _ _ valid378 orbit378 (And.intro good444 (And.intro good488 (And.intro good444 (And.intro good488 (And.intro good486 (True.intro))))))
def edges379 : List Edge := [⟨14,⟨2,4,8,1,16,32,64⟩,row415.ts⟩,⟨19,⟨2,1,16,4,8,32,64⟩,row445.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row489.ts⟩,⟨35,⟨2,1,32,4,8,16,64⟩,row445.ts⟩,⟨44,⟨1,2,4,8,32,16,64⟩,row489.ts⟩,⟨67,⟨2,1,4,64,8,16,32⟩,row478.ts⟩,⟨74,⟨1,2,4,8,16,32,64⟩,row491.ts⟩,⟨76,⟨1,2,4,8,16,32,64⟩,row492.ts⟩]
theorem orbit379 : orbit row379.ts edges379 = true := by decide +kernel
theorem good379 : Good row379.ts := close _ _ valid379 orbit379 (And.intro good415 (And.intro good445 (And.intro good489 (And.intro good445 (And.intro good489 (And.intro good478 (And.intro good491 (And.intro good492 (True.intro)))))))))
def edges380 : List Edge := [⟨14,⟨2,4,8,1,16,32,64⟩,row416.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row490.ts⟩,⟨44,⟨1,2,4,8,32,16,64⟩,row490.ts⟩,⟨67,⟨1,2,4,8,64,16,32⟩,row483.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row492.ts⟩,⟨74,⟨1,2,8,4,16,32,64⟩,row492.ts⟩]
theorem orbit380 : orbit row380.ts edges380 = true := by decide +kernel
theorem good380 : Good row380.ts := close _ _ valid380 orbit380 (And.intro good416 (And.intro good490 (And.intro good490 (And.intro good483 (And.intro good492 (And.intro good492 (True.intro)))))))
def edges381 : List Edge := [⟨21,⟨4,1,2,16,8,32,64⟩,row471.ts⟩,⟨28,⟨1,4,2,8,16,32,64⟩,row488.ts⟩,⟨35,⟨2,1,4,32,8,16,64⟩,row471.ts⟩,⟨42,⟨1,2,4,8,32,16,64⟩,row488.ts⟩]
theorem orbit381 : orbit row381.ts edges381 = true := by decide +kernel
theorem good381 : Good row381.ts := close _ _ valid381 orbit381 (And.intro good471 (And.intro good488 (And.intro good471 (And.intro good488 (True.intro)))))
def edges382 : List Edge := [⟨14,⟨2,4,8,1,16,32,64⟩,row418.ts⟩,⟨21,⟨4,1,2,16,8,32,64⟩,row473.ts⟩,⟨28,⟨1,4,2,8,16,32,64⟩,row489.ts⟩,⟨35,⟨2,1,4,32,8,16,64⟩,row473.ts⟩,⟨42,⟨1,2,4,8,32,16,64⟩,row489.ts⟩,⟨74,⟨1,2,4,8,16,64,32⟩,row492.ts⟩,⟨76,⟨1,4,2,8,32,64,16⟩,row492.ts⟩]
theorem orbit382 : orbit row382.ts edges382 = true := by decide +kernel
theorem good382 : Good row382.ts := close _ _ valid382 orbit382 (And.intro good418 (And.intro good473 (And.intro good489 (And.intro good473 (And.intro good489 (And.intro good492 (And.intro good492 (True.intro))))))))
def edges383 : List Edge := [⟨14,⟨2,4,8,1,16,32,64⟩,row419.ts⟩,⟨28,⟨1,4,2,8,16,32,64⟩,row490.ts⟩,⟨35,⟨2,1,4,32,8,16,64⟩,row474.ts⟩,⟨42,⟨1,2,8,4,32,16,64⟩,row489.ts⟩,⟨70,⟨1,2,4,8,16,64,32⟩,row492.ts⟩,⟨76,⟨1,2,4,8,16,32,64⟩,row493.ts⟩]
theorem orbit383 : orbit row383.ts edges383 = true := by decide +kernel
theorem good383 : Good row383.ts := close _ _ valid383 orbit383 (And.intro good419 (And.intro good490 (And.intro good474 (And.intro good489 (And.intro good492 (And.intro good493 (True.intro)))))))
def edges384 : List Edge := [⟨13,⟨1,4,8,2,32,64,16⟩,row463.ts⟩,⟨21,⟨1,4,16,2,32,64,8⟩,row463.ts⟩,⟨25,⟨1,8,16,2,32,4,64⟩,row466.ts⟩,⟨38,⟨4,1,2,32,64,8,16⟩,row486.ts⟩,⟨73,⟨1,2,4,8,16,32,64⟩,row494.ts⟩,⟨81,⟨1,2,4,16,8,32,64⟩,row494.ts⟩]
theorem orbit384 : orbit row384.ts edges384 = true := by decide +kernel
theorem good384 : Good row384.ts := close _ _ valid384 orbit384 (And.intro good463 (And.intro good463 (And.intro good466 (And.intro good486 (And.intro good494 (And.intro good494 (True.intro)))))))
def edges385 : List Edge := [⟨21,⟨1,2,4,16,8,32,64⟩,row479.ts⟩,⟨25,⟨1,2,8,16,4,32,64⟩,row479.ts⟩,⟨49,⟨16,1,2,32,64,4,8⟩,row486.ts⟩]
theorem orbit385 : orbit row385.ts edges385 = true := by decide +kernel
theorem good385 : Good row385.ts := close _ _ valid385 orbit385 (And.intro good479 (And.intro good479 (And.intro good486 (True.intro))))
def edges386 : List Edge := [⟨13,⟨1,4,8,2,32,64,16⟩,row449.ts⟩,⟨14,⟨2,1,4,8,16,32,64⟩,row483.ts⟩,⟨21,⟨1,2,4,16,8,32,64⟩,row481.ts⟩,⟨25,⟨1,2,8,16,4,32,64⟩,row481.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row494.ts⟩,⟨81,⟨1,2,4,8,16,64,32⟩,row494.ts⟩]
theorem orbit386 : orbit row386.ts edges386 = true := by decide +kernel
theorem good386 : Good row386.ts := close _ _ valid386 orbit386 (And.intro good449 (And.intro good483 (And.intro good481 (And.intro good481 (And.intro good494 (And.intro good494 (True.intro)))))))
def edges387 : List Edge := [⟨13,⟨1,4,8,2,32,64,16⟩,row464.ts⟩,⟨21,⟨1,4,16,2,64,32,8⟩,row464.ts⟩,⟨25,⟨1,2,8,16,4,32,64⟩,row482.ts⟩,⟨49,⟨1,2,4,16,8,32,64⟩,row494.ts⟩,⟨73,⟨1,2,4,8,16,64,32⟩,row494.ts⟩]
theorem orbit387 : orbit row387.ts edges387 = true := by decide +kernel
theorem good387 : Good row387.ts := close _ _ valid387 orbit387 (And.intro good464 (And.intro good464 (And.intro good482 (And.intro good494 (And.intro good494 (True.intro))))))
def edges388 : List Edge := [⟨13,⟨1,2,4,8,16,32,64⟩,row480.ts⟩,⟨14,⟨2,1,4,8,16,64,32⟩,row480.ts⟩]
theorem orbit388 : orbit row388.ts edges388 = true := by decide +kernel
theorem good388 : Good row388.ts := close _ _ valid388 orbit388 (And.intro good480 (And.intro good480 (True.intro)))
def edges389 : List Edge := [⟨13,⟨1,4,8,2,64,16,32⟩,row467.ts⟩,⟨21,⟨1,4,16,2,64,8,32⟩,row467.ts⟩,⟨25,⟨1,8,16,2,64,4,32⟩,row467.ts⟩,⟨37,⟨1,4,32,2,64,8,16⟩,row467.ts⟩,⟨41,⟨1,8,32,2,64,4,16⟩,row467.ts⟩,⟨49,⟨1,16,32,2,64,4,8⟩,row467.ts⟩,⟨67,⟨1,2,64,4,8,16,32⟩,row446.ts⟩,⟨70,⟨4,1,2,64,8,16,32⟩,row491.ts⟩,⟨74,⟨8,1,2,64,4,16,32⟩,row491.ts⟩,⟨82,⟨16,1,2,64,4,8,32⟩,row491.ts⟩,⟨98,⟨32,1,2,64,4,8,16⟩,row491.ts⟩]
theorem orbit389 : orbit row389.ts edges389 = true := by decide +kernel
theorem good389 : Good row389.ts := close _ _ valid389 orbit389 (And.intro good467 (And.intro good467 (And.intro good467 (And.intro good467 (And.intro good467 (And.intro good467 (And.intro good446 (And.intro good491 (And.intro good491 (And.intro good491 (And.intro good491 (True.intro))))))))))))
def edges390 : List Edge := [⟨37,⟨1,4,2,32,64,8,16⟩,row481.ts⟩,⟨41,⟨1,8,2,32,64,4,16⟩,row481.ts⟩,⟨49,⟨1,16,2,32,64,4,8⟩,row481.ts⟩,⟨67,⟨1,2,64,4,8,16,32⟩,row447.ts⟩,⟨70,⟨4,1,2,64,8,16,32⟩,row492.ts⟩,⟨74,⟨8,1,2,64,4,16,32⟩,row492.ts⟩,⟨82,⟨16,1,2,64,4,8,32⟩,row492.ts⟩,⟨97,⟨32,1,2,64,4,8,16⟩,row491.ts⟩]
theorem orbit390 : orbit row390.ts edges390 = true := by decide +kernel
theorem good390 : Good row390.ts := close _ _ valid390 orbit390 (And.intro good481 (And.intro good481 (And.intro good481 (And.intro good447 (And.intro good492 (And.intro good492 (And.intro good492 (And.intro good491 (True.intro)))))))))
def edges391 : List Edge := [⟨14,⟨2,1,4,8,16,32,64⟩,row484.ts⟩,⟨49,⟨1,2,16,32,4,8,64⟩,row484.ts⟩,⟨67,⟨1,2,64,4,8,16,32⟩,row451.ts⟩,⟨70,⟨4,2,1,64,16,32,8⟩,row492.ts⟩,⟨74,⟨8,2,1,64,16,32,4⟩,row492.ts⟩,⟨81,⟨16,1,2,64,4,8,32⟩,row492.ts⟩,⟨97,⟨32,1,2,64,4,8,16⟩,row492.ts⟩]
theorem orbit391 : orbit row391.ts edges391 = true := by decide +kernel
theorem good391 : Good row391.ts := close _ _ valid391 orbit391 (And.intro good484 (And.intro good484 (And.intro good451 (And.intro good492 (And.intro good492 (And.intro good492 (And.intro good492 (True.intro))))))))
def edges392 : List Edge := [⟨13,⟨1,4,8,2,32,64,16⟩,row450.ts⟩,⟨21,⟨1,4,16,2,32,64,8⟩,row465.ts⟩,⟨25,⟨1,8,16,2,32,64,4⟩,row465.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row494.ts⟩,⟨35,⟨1,2,32,4,8,16,64⟩,row450.ts⟩,⟨67,⟨1,2,64,4,8,16,32⟩,row465.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row495.ts⟩,⟨97,⟨1,32,64,4,8,16,2⟩,row465.ts⟩,⟨98,⟨1,4,2,32,64,8,16⟩,row494.ts⟩]
theorem orbit392 : orbit row392.ts edges392 = true := by decide +kernel
theorem good392 : Good row392.ts := close _ _ valid392 orbit392 (And.intro good450 (And.intro good465 (And.intro good465 (And.intro good494 (And.intro good450 (And.intro good465 (And.intro good495 (And.intro good465 (And.intro good494 (True.intro))))))))))
def edges393 : List Edge := [⟨21,⟨1,4,2,16,32,8,64⟩,row482.ts⟩,⟨25,⟨1,8,2,16,32,4,64⟩,row482.ts⟩,⟨35,⟨1,2,32,4,8,16,64⟩,row454.ts⟩,⟨49,⟨1,16,32,64,2,4,8⟩,row478.ts⟩,⟨67,⟨1,64,2,16,32,4,8⟩,row481.ts⟩,⟨98,⟨1,2,4,8,16,32,64⟩,row496.ts⟩]
theorem orbit393 : orbit row393.ts edges393 = true := by decide +kernel
theorem good393 : Good row393.ts := close _ _ valid393 orbit393 (And.intro good482 (And.intro good482 (And.intro good454 (And.intro good478 (And.intro good481 (And.intro good496 (True.intro)))))))
def edges394 : List Edge := [⟨35,⟨1,2,32,4,8,16,64⟩,row455.ts⟩,⟨49,⟨16,1,2,32,64,4,8⟩,row483.ts⟩,⟨67,⟨1,2,16,64,4,8,32⟩,row484.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row496.ts⟩]
theorem orbit394 : orbit row394.ts edges394 = true := by decide +kernel
theorem good394 : Good row394.ts := close _ _ valid394 orbit394 (And.intro good455 (And.intro good483 (And.intro good484 (And.intro good496 (True.intro)))))
def edges395 : List Edge := [⟨35,⟨1,2,32,4,8,16,64⟩,row453.ts⟩,⟨38,⟨4,1,2,32,8,16,64⟩,row493.ts⟩,⟨42,⟨8,1,2,32,4,16,64⟩,row493.ts⟩,⟨49,⟨16,1,32,2,4,8,64⟩,row492.ts⟩,⟨67,⟨64,1,2,32,4,8,16⟩,row492.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row496.ts⟩]
theorem orbit395 : orbit row395.ts edges395 = true := by decide +kernel
theorem good395 : Good row395.ts := close _ _ valid395 orbit395 (And.intro good453 (And.intro good493 (And.intro good493 (And.intro good492 (And.intro good492 (And.intro good496 (True.intro)))))))
def edges396 : List Edge := [⟨13,⟨1,4,8,2,32,64,16⟩,row479.ts⟩,⟨35,⟨1,2,32,4,8,16,64⟩,row477.ts⟩,⟨67,⟨1,2,64,8,4,16,32⟩,row477.ts⟩,⟨98,⟨1,2,4,8,16,32,64⟩,row497.ts⟩]
theorem orbit396 : orbit row396.ts edges396 = true := by decide +kernel
theorem good396 : Good row396.ts := close _ _ valid396 orbit396 (And.intro good479 (And.intro good477 (And.intro good477 (And.intro good497 (True.intro)))))
def edges397 : List Edge := [⟨35,⟨1,32,2,4,64,8,16⟩,row470.ts⟩,⟨38,⟨2,4,32,64,1,8,16⟩,row474.ts⟩,⟨50,⟨2,1,8,16,4,32,64⟩,row496.ts⟩,⟨67,⟨2,64,1,4,32,8,16⟩,row473.ts⟩,⟨73,⟨1,2,4,8,16,32,64⟩,row497.ts⟩]
theorem orbit397 : orbit row397.ts edges397 = true := by decide +kernel
theorem good397 : Good row397.ts := close _ _ valid397 orbit397 (And.intro good470 (And.intro good474 (And.intro good496 (And.intro good473 (And.intro good497 (True.intro))))))
def edges398 : List Edge := [⟨13,⟨1,4,8,2,16,32,64⟩,row469.ts⟩,⟨14,⟨2,4,8,1,32,16,64⟩,row469.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row498.ts⟩,⟨50,⟨2,1,4,8,32,16,64⟩,row498.ts⟩,⟨76,⟨4,8,16,32,64,1,2⟩,row497.ts⟩]
theorem orbit398 : orbit row398.ts edges398 = true := by decide +kernel
theorem good398 : Good row398.ts := close _ _ valid398 orbit398 (And.intro good469 (And.intro good469 (And.intro good498 (And.intro good498 (And.intro good497 (True.intro))))))
def edges399 : List Edge := [⟨13,⟨1,4,8,2,16,32,64⟩,row471.ts⟩,⟨19,⟨1,2,16,4,8,32,64⟩,row471.ts⟩,⟨44,⟨1,2,4,8,16,32,64⟩,row498.ts⟩,⟨50,⟨1,4,2,16,8,32,64⟩,row498.ts⟩]
theorem orbit399 : orbit row399.ts edges399 = true := by decide +kernel
theorem good399 : Good row399.ts := close _ _ valid399 orbit399 (And.intro good471 (And.intro good471 (And.intro good498 (And.intro good498 (True.intro)))))
def edges400 : List Edge := [⟨13,⟨1,4,8,2,16,32,64⟩,row472.ts⟩,⟨14,⟨2,8,4,1,16,32,64⟩,row472.ts⟩,⟨44,⟨4,8,16,32,64,1,2⟩,row497.ts⟩]
theorem orbit400 : orbit row400.ts edges400 = true := by decide +kernel
theorem good400 : Good row400.ts := close _ _ valid400 orbit400 (And.intro good472 (And.intro good472 (And.intro good497 (True.intro))))
def edges157 : List Edge := [⟨25,⟨1,2,4,8,16,32,64⟩,row276.ts⟩,⟨26,⟨2,1,4,8,16,32,64⟩,row276.ts⟩,⟨28,⟨4,1,2,8,16,32,64⟩,row276.ts⟩,⟨35,⟨1,2,4,8,16,32,64⟩,row277.ts⟩,⟨37,⟨1,4,2,8,16,32,64⟩,row277.ts⟩,⟨38,⟨2,4,1,8,16,32,64⟩,row277.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row277.ts⟩,⟨69,⟨1,4,2,8,16,64,32⟩,row277.ts⟩,⟨70,⟨2,4,1,8,16,64,32⟩,row277.ts⟩]
theorem orbit157 : orbit row157.ts edges157 = true := by decide +kernel
theorem good157 : Good row157.ts := close _ _ valid157 orbit157 (And.intro good276 (And.intro good276 (And.intro good276 (And.intro good277 (And.intro good277 (And.intro good277 (And.intro good277 (And.intro good277 (And.intro good277 (True.intro))))))))))
def edges158 : List Edge := [⟨22,⟨1,2,4,8,16,32,64⟩,row276.ts⟩,⟨26,⟨1,2,8,4,16,32,64⟩,row276.ts⟩,⟨28,⟨1,4,8,2,16,32,64⟩,row276.ts⟩,⟨35,⟨1,2,4,8,16,32,64⟩,row278.ts⟩,⟨37,⟨1,4,2,8,16,32,64⟩,row278.ts⟩,⟨41,⟨1,8,2,4,16,32,64⟩,row278.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row278.ts⟩,⟨69,⟨1,4,2,8,16,64,32⟩,row278.ts⟩,⟨73,⟨1,8,2,4,16,64,32⟩,row278.ts⟩]
theorem orbit158 : orbit row158.ts edges158 = true := by decide +kernel
theorem good158 : Good row158.ts := close _ _ valid158 orbit158 (And.intro good276 (And.intro good276 (And.intro good276 (And.intro good278 (And.intro good278 (And.intro good278 (And.intro good278 (And.intro good278 (And.intro good278 (True.intro))))))))))
def edges159 : List Edge := [⟨22,⟨2,1,4,8,16,32,64⟩,row276.ts⟩,⟨25,⟨1,2,8,4,16,32,64⟩,row276.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row279.ts⟩,⟨35,⟨1,2,4,8,16,32,64⟩,row280.ts⟩,⟨38,⟨1,2,4,8,16,32,64⟩,row281.ts⟩,⟨41,⟨2,1,8,4,16,32,64⟩,row281.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row280.ts⟩,⟨70,⟨1,2,4,8,16,64,32⟩,row281.ts⟩,⟨73,⟨2,1,8,4,16,64,32⟩,row281.ts⟩]
theorem orbit159 : orbit row159.ts edges159 = true := by decide +kernel
theorem good159 : Good row159.ts := close _ _ valid159 orbit159 (And.intro good276 (And.intro good276 (And.intro good279 (And.intro good280 (And.intro good281 (And.intro good281 (And.intro good280 (And.intro good281 (And.intro good281 (True.intro))))))))))
def edges160 : List Edge := [⟨22,⟨1,2,4,8,16,32,64⟩,row277.ts⟩,⟨25,⟨1,2,4,8,16,32,64⟩,row278.ts⟩,⟨26,⟨1,2,4,8,16,32,64⟩,row280.ts⟩,⟨37,⟨1,2,4,8,16,32,64⟩,row282.ts⟩,⟨38,⟨1,2,4,8,16,32,64⟩,row283.ts⟩,⟨41,⟨1,2,4,8,16,32,64⟩,row284.ts⟩,⟨67,⟨1,2,4,8,16,32,64⟩,row285.ts⟩,⟨69,⟨1,2,4,8,16,32,64⟩,row286.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row287.ts⟩,⟨73,⟨1,2,4,8,16,32,64⟩,row288.ts⟩]
theorem orbit160 : orbit row160.ts edges160 = true := by decide +kernel
theorem good160 : Good row160.ts := close _ _ valid160 orbit160 (And.intro good277 (And.intro good278 (And.intro good280 (And.intro good282 (And.intro good283 (And.intro good284 (And.intro good285 (And.intro good286 (And.intro good287 (And.intro good288 (True.intro)))))))))))
def edges161 : List Edge := [⟨22,⟨2,4,1,8,16,32,64⟩,row277.ts⟩,⟨26,⟨1,2,4,8,16,32,64⟩,row281.ts⟩,⟨28,⟨1,4,2,8,16,32,64⟩,row281.ts⟩,⟨35,⟨1,2,4,8,16,32,64⟩,row283.ts⟩,⟨37,⟨1,4,2,8,16,32,64⟩,row283.ts⟩,⟨41,⟨1,2,4,8,16,32,64⟩,row289.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row287.ts⟩,⟨69,⟨1,4,2,8,16,64,32⟩,row287.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row290.ts⟩]
theorem orbit161 : orbit row161.ts edges161 = true := by decide +kernel
theorem good161 : Good row161.ts := close _ _ valid161 orbit161 (And.intro good277 (And.intro good281 (And.intro good281 (And.intro good283 (And.intro good283 (And.intro good289 (And.intro good287 (And.intro good287 (And.intro good290 (True.intro))))))))))
def edges162 : List Edge := [⟨25,⟨1,8,2,4,16,32,64⟩,row278.ts⟩,⟨26,⟨2,1,8,4,16,32,64⟩,row281.ts⟩,⟨28,⟨4,1,8,2,16,32,64⟩,row281.ts⟩,⟨35,⟨1,2,4,8,16,32,64⟩,row284.ts⟩,⟨37,⟨1,4,2,8,16,32,64⟩,row284.ts⟩,⟨38,⟨1,2,4,8,16,32,64⟩,row289.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row288.ts⟩,⟨69,⟨1,4,2,8,16,64,32⟩,row288.ts⟩,⟨73,⟨1,2,4,8,16,32,64⟩,row291.ts⟩]
theorem orbit162 : orbit row162.ts edges162 = true := by decide +kernel
theorem good162 : Good row162.ts := close _ _ valid162 orbit162 (And.intro good278 (And.intro good281 (And.intro good281 (And.intro good284 (And.intro good284 (And.intro good289 (And.intro good288 (And.intro good288 (And.intro good291 (True.intro))))))))))
def edges163 : List Edge := [⟨21,⟨1,4,2,8,16,32,64⟩,row280.ts⟩,⟨22,⟨2,4,1,8,16,32,64⟩,row281.ts⟩,⟨25,⟨8,1,4,2,16,32,64⟩,row281.ts⟩,⟨38,⟨4,1,2,8,32,16,64⟩,row289.ts⟩,⟨41,⟨1,4,8,2,32,16,64⟩,row289.ts⟩,⟨42,⟨1,2,4,8,16,32,64⟩,row292.ts⟩,⟨69,⟨1,2,4,8,16,32,64⟩,row293.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row294.ts⟩,⟨73,⟨4,8,1,2,16,32,64⟩,row294.ts⟩]
theorem orbit163 : orbit row163.ts edges163 = true := by decide +kernel
theorem good163 : Good row163.ts := close _ _ valid163 orbit163 (And.intro good280 (And.intro good281 (And.intro good281 (And.intro good289 (And.intro good289 (And.intro good292 (And.intro good293 (And.intro good294 (And.intro good294 (True.intro))))))))))
def edges164 : List Edge := [⟨21,⟨1,2,4,8,16,32,64⟩,row285.ts⟩,⟨22,⟨2,1,4,8,16,32,64⟩,row285.ts⟩,⟨25,⟨1,2,8,4,16,32,64⟩,row285.ts⟩,⟨26,⟨2,1,8,4,16,32,64⟩,row285.ts⟩,⟨37,⟨1,2,4,8,32,16,64⟩,row285.ts⟩,⟨38,⟨2,1,4,8,32,16,64⟩,row285.ts⟩,⟨41,⟨1,2,8,4,32,16,64⟩,row285.ts⟩,⟨42,⟨2,1,8,4,32,16,64⟩,row285.ts⟩,⟨69,⟨1,2,4,8,64,16,32⟩,row285.ts⟩,⟨70,⟨2,1,4,8,64,16,32⟩,row285.ts⟩,⟨73,⟨1,2,8,4,64,16,32⟩,row285.ts⟩,⟨74,⟨2,1,8,4,64,16,32⟩,row285.ts⟩]
theorem orbit164 : orbit row164.ts edges164 = true := by decide +kernel
theorem good164 : Good row164.ts := close _ _ valid164 orbit164 (And.intro good285 (And.intro good285 (And.intro good285 (And.intro good285 (And.intro good285 (And.intro good285 (And.intro good285 (And.intro good285 (And.intro good285 (And.intro good285 (And.intro good285 (And.intro good285 (True.intro)))))))))))))
def edges165 : List Edge := [⟨21,⟨1,2,4,8,16,32,64⟩,row286.ts⟩,⟨22,⟨2,1,4,8,16,32,64⟩,row287.ts⟩,⟨25,⟨1,2,8,4,16,32,64⟩,row288.ts⟩,⟨37,⟨1,2,4,8,32,16,64⟩,row286.ts⟩,⟨38,⟨2,1,4,8,32,16,64⟩,row287.ts⟩,⟨41,⟨1,2,8,4,32,16,64⟩,row288.ts⟩,⟨67,⟨1,2,4,8,64,16,32⟩,row285.ts⟩,⟨70,⟨4,1,2,8,64,16,32⟩,row290.ts⟩,⟨73,⟨1,4,8,2,64,16,32⟩,row291.ts⟩,⟨74,⟨1,4,2,8,64,16,32⟩,row293.ts⟩]
theorem orbit165 : orbit row165.ts edges165 = true := by decide +kernel
theorem good165 : Good row165.ts := close _ _ valid165 orbit165 (And.intro good286 (And.intro good287 (And.intro good288 (And.intro good286 (And.intro good287 (And.intro good288 (And.intro good285 (And.intro good290 (And.intro good291 (And.intro good293 (True.intro)))))))))))
def edges166 : List Edge := [⟨21,⟨1,4,2,8,16,32,64⟩,row287.ts⟩,⟨22,⟨2,4,1,8,16,64,32⟩,row287.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row294.ts⟩,⟨35,⟨1,2,4,8,32,16,64⟩,row287.ts⟩,⟨38,⟨4,2,1,8,32,64,16⟩,row287.ts⟩,⟨42,⟨1,4,2,8,32,16,64⟩,row294.ts⟩,⟨67,⟨2,1,4,8,64,16,32⟩,row287.ts⟩,⟨69,⟨4,1,2,8,64,32,16⟩,row287.ts⟩,⟨73,⟨2,4,1,8,64,16,32⟩,row294.ts⟩]
theorem orbit166 : orbit row166.ts edges166 = true := by decide +kernel
theorem good166 : Good row166.ts := close _ _ valid166 orbit166 (And.intro good287 (And.intro good287 (And.intro good294 (And.intro good287 (And.intro good287 (And.intro good294 (And.intro good287 (And.intro good287 (And.intro good294 (True.intro))))))))))
def edges167 : List Edge := [⟨21,⟨1,4,2,8,16,32,64⟩,row288.ts⟩,⟨25,⟨1,8,2,4,16,64,32⟩,row288.ts⟩,⟨28,⟨4,8,1,2,16,32,64⟩,row294.ts⟩,⟨35,⟨1,2,4,8,32,16,64⟩,row288.ts⟩,⟨41,⟨1,8,4,2,32,64,16⟩,row288.ts⟩,⟨42,⟨2,8,1,4,32,16,64⟩,row294.ts⟩,⟨67,⟨1,2,8,4,64,16,32⟩,row288.ts⟩,⟨69,⟨1,4,8,2,64,32,16⟩,row288.ts⟩,⟨70,⟨2,4,1,8,64,16,32⟩,row294.ts⟩]
theorem orbit167 : orbit row167.ts edges167 = true := by decide +kernel
theorem good167 : Good row167.ts := close _ _ valid167 orbit167 (And.intro good288 (And.intro good288 (And.intro good294 (And.intro good288 (And.intro good288 (And.intro good294 (And.intro good288 (And.intro good288 (And.intro good294 (True.intro))))))))))
def edges168 : List Edge := [⟨14,⟨1,2,4,8,16,32,64⟩,row278.ts⟩,⟨22,⟨1,2,4,16,8,32,64⟩,row278.ts⟩,⟨26,⟨1,2,8,16,4,32,64⟩,row278.ts⟩,⟨37,⟨1,2,4,8,16,32,64⟩,row295.ts⟩,⟨41,⟨1,2,8,4,16,32,64⟩,row295.ts⟩,⟨49,⟨1,2,16,4,8,32,64⟩,row295.ts⟩,⟨67,⟨1,2,4,8,16,32,64⟩,row296.ts⟩,⟨69,⟨1,2,4,8,16,32,64⟩,row297.ts⟩,⟨73,⟨1,2,8,4,16,32,64⟩,row297.ts⟩,⟨81,⟨1,2,16,4,8,32,64⟩,row297.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row298.ts⟩]
theorem orbit168 : orbit row168.ts edges168 = true := by decide +kernel
theorem good168 : Good row168.ts := close _ _ valid168 orbit168 (And.intro good278 (And.intro good278 (And.intro good278 (And.intro good295 (And.intro good295 (And.intro good295 (And.intro good296 (And.intro good297 (And.intro good297 (And.intro good297 (And.intro good298 (True.intro))))))))))))
def edges169 : List Edge := [⟨35,⟨1,2,4,8,16,32,64⟩,row298.ts⟩,⟨37,⟨1,4,2,8,16,32,64⟩,row298.ts⟩,⟨41,⟨1,8,2,4,16,32,64⟩,row298.ts⟩,⟨49,⟨1,16,2,4,8,32,64⟩,row298.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row298.ts⟩,⟨69,⟨1,4,2,8,16,64,32⟩,row298.ts⟩,⟨73,⟨1,8,2,4,16,64,32⟩,row298.ts⟩,⟨81,⟨1,16,2,4,8,64,32⟩,row298.ts⟩]
theorem orbit169 : orbit row169.ts edges169 = true := by decide +kernel
theorem good169 : Good row169.ts := close _ _ valid169 orbit169 (And.intro good298 (And.intro good298 (And.intro good298 (And.intro good298 (And.intro good298 (And.intro good298 (And.intro good298 (And.intro good298 (True.intro)))))))))
def edges170 : List Edge := [⟨14,⟨1,2,4,8,16,32,64⟩,row279.ts⟩,⟨22,⟨1,2,4,16,8,32,64⟩,row279.ts⟩,⟨25,⟨1,8,16,2,4,32,64⟩,row276.ts⟩,⟨38,⟨1,2,4,8,16,32,64⟩,row299.ts⟩,⟨41,⟨1,2,4,8,16,32,64⟩,row300.ts⟩,⟨49,⟨1,2,4,16,8,32,64⟩,row300.ts⟩,⟨70,⟨1,2,4,8,16,64,32⟩,row299.ts⟩,⟨73,⟨1,2,4,8,16,64,32⟩,row300.ts⟩,⟨81,⟨1,2,4,16,8,64,32⟩,row300.ts⟩]
theorem orbit170 : orbit row170.ts edges170 = true := by decide +kernel
theorem good170 : Good row170.ts := close _ _ valid170 orbit170 (And.intro good279 (And.intro good279 (And.intro good276 (And.intro good299 (And.intro good300 (And.intro good300 (And.intro good299 (And.intro good300 (And.intro good300 (True.intro))))))))))
def edges171 : List Edge := [⟨14,⟨1,2,4,8,16,32,64⟩,row280.ts⟩,⟨22,⟨1,2,4,16,8,32,64⟩,row280.ts⟩,⟨25,⟨1,2,8,16,4,32,64⟩,row278.ts⟩,⟨38,⟨1,2,4,8,16,32,64⟩,row301.ts⟩,⟨41,⟨1,2,4,8,16,32,64⟩,row302.ts⟩,⟨49,⟨1,2,4,16,8,32,64⟩,row302.ts⟩,⟨67,⟨1,2,4,8,16,32,64⟩,row303.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row304.ts⟩,⟨73,⟨1,2,4,8,16,32,64⟩,row305.ts⟩,⟨81,⟨1,2,4,16,8,32,64⟩,row305.ts⟩]
theorem orbit171 : orbit row171.ts edges171 = true := by decide +kernel
theorem good171 : Good row171.ts := close _ _ valid171 orbit171 (And.intro good280 (And.intro good280 (And.intro good278 (And.intro good301 (And.intro good302 (And.intro good302 (And.intro good303 (And.intro good304 (And.intro good305 (And.intro good305 (True.intro)))))))))))
def edges172 : List Edge := [⟨14,⟨1,2,4,8,16,32,64⟩,row281.ts⟩,⟨22,⟨1,2,4,16,8,32,64⟩,row281.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row299.ts⟩,⟨35,⟨1,2,4,8,16,32,64⟩,row301.ts⟩,⟨41,⟨1,2,4,8,16,32,64⟩,row306.ts⟩,⟨49,⟨1,2,4,16,8,32,64⟩,row306.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row304.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row307.ts⟩]
theorem orbit172 : orbit row172.ts edges172 = true := by decide +kernel
theorem good172 : Good row172.ts := close _ _ valid172 orbit172 (And.intro good281 (And.intro good281 (And.intro good299 (And.intro good301 (And.intro good306 (And.intro good306 (And.intro good304 (And.intro good307 (True.intro)))))))))
def edges173 : List Edge := [⟨14,⟨2,1,8,4,16,32,64⟩,row281.ts⟩,⟨25,⟨1,8,2,16,4,32,64⟩,row278.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row300.ts⟩,⟨35,⟨1,2,4,8,16,32,64⟩,row302.ts⟩,⟨38,⟨1,2,4,8,16,32,64⟩,row306.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row308.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row305.ts⟩,⟨73,⟨1,2,4,8,16,32,64⟩,row309.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row310.ts⟩]
theorem orbit173 : orbit row173.ts edges173 = true := by decide +kernel
theorem good173 : Good row173.ts := close _ _ valid173 orbit173 (And.intro good281 (And.intro good278 (And.intro good300 (And.intro good302 (And.intro good306 (And.intro good308 (And.intro good305 (And.intro good309 (And.intro good310 (True.intro))))))))))
def edges174 : List Edge := [⟨14,⟨1,2,4,8,16,32,64⟩,row282.ts⟩,⟨22,⟨1,2,4,16,8,32,64⟩,row282.ts⟩,⟨25,⟨1,2,4,8,16,32,64⟩,row295.ts⟩,⟨38,⟨1,2,4,32,8,16,64⟩,row282.ts⟩,⟨41,⟨1,2,4,8,32,16,64⟩,row295.ts⟩,⟨49,⟨1,2,4,16,32,8,64⟩,row295.ts⟩,⟨67,⟨1,2,4,8,16,32,64⟩,row311.ts⟩,⟨69,⟨1,4,2,8,16,32,64⟩,row311.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row312.ts⟩,⟨73,⟨1,2,4,8,16,32,64⟩,row313.ts⟩,⟨81,⟨1,2,4,16,8,32,64⟩,row313.ts⟩,⟨97,⟨1,2,4,32,8,16,64⟩,row313.ts⟩]
theorem orbit174 : orbit row174.ts edges174 = true := by decide +kernel
theorem good174 : Good row174.ts := close _ _ valid174 orbit174 (And.intro good282 (And.intro good282 (And.intro good295 (And.intro good282 (And.intro good295 (And.intro good295 (And.intro good311 (And.intro good311 (And.intro good312 (And.intro good313 (And.intro good313 (And.intro good313 (True.intro)))))))))))))
def edges175 : List Edge := [⟨14,⟨1,2,4,8,16,32,64⟩,row283.ts⟩,⟨22,⟨1,2,4,16,8,32,64⟩,row283.ts⟩,⟨26,⟨1,2,4,8,16,32,64⟩,row301.ts⟩,⟨37,⟨1,2,4,32,8,16,64⟩,row282.ts⟩,⟨41,⟨1,2,8,4,32,16,64⟩,row302.ts⟩,⟨49,⟨1,2,16,4,32,8,64⟩,row302.ts⟩,⟨67,⟨1,2,4,8,16,32,64⟩,row314.ts⟩,⟨69,⟨1,2,4,8,16,32,64⟩,row315.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row316.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row317.ts⟩]
theorem orbit175 : orbit row175.ts edges175 = true := by decide +kernel
theorem good175 : Good row175.ts := close _ _ valid175 orbit175 (And.intro good283 (And.intro good283 (And.intro good301 (And.intro good282 (And.intro good302 (And.intro good302 (And.intro good314 (And.intro good315 (And.intro good316 (And.intro good317 (True.intro)))))))))))
def edges176 : List Edge := [⟨14,⟨1,2,4,8,16,32,64⟩,row284.ts⟩,⟨25,⟨1,2,8,4,16,32,64⟩,row295.ts⟩,⟨26,⟨1,2,4,8,16,32,64⟩,row302.ts⟩,⟨37,⟨1,2,4,8,32,16,64⟩,row295.ts⟩,⟨38,⟨1,2,8,4,32,16,64⟩,row302.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row318.ts⟩,⟨67,⟨1,2,4,8,16,32,64⟩,row319.ts⟩,⟨69,⟨1,2,4,8,16,32,64⟩,row320.ts⟩,⟨73,⟨1,2,8,4,32,16,64⟩,row320.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row321.ts⟩,⟨97,⟨1,2,8,4,32,16,64⟩,row321.ts⟩]
theorem orbit176 : orbit row176.ts edges176 = true := by decide +kernel
theorem good176 : Good row176.ts := close _ _ valid176 orbit176 (And.intro good284 (And.intro good295 (And.intro good302 (And.intro good295 (And.intro good302 (And.intro good318 (And.intro good319 (And.intro good320 (And.intro good320 (And.intro good321 (And.intro good321 (True.intro))))))))))))
def edges177 : List Edge := [⟨14,⟨1,2,4,8,16,32,64⟩,row285.ts⟩,⟨22,⟨1,2,4,16,8,32,64⟩,row285.ts⟩,⟨25,⟨1,2,4,8,16,32,64⟩,row296.ts⟩,⟨26,⟨1,2,4,8,16,32,64⟩,row303.ts⟩,⟨37,⟨1,2,4,8,16,32,64⟩,row311.ts⟩,⟨38,⟨1,2,4,8,16,32,64⟩,row314.ts⟩,⟨41,⟨1,2,4,8,16,32,64⟩,row319.ts⟩,⟨49,⟨1,2,4,16,8,32,64⟩,row319.ts⟩,⟨69,⟨1,2,4,8,16,64,32⟩,row311.ts⟩,⟨70,⟨1,2,4,8,16,64,32⟩,row314.ts⟩,⟨73,⟨1,2,4,8,16,64,32⟩,row319.ts⟩,⟨81,⟨1,2,4,16,8,64,32⟩,row319.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row322.ts⟩]
theorem orbit177 : orbit row177.ts edges177 = true := by decide +kernel
theorem good177 : Good row177.ts := close _ _ valid177 orbit177 (And.intro good285 (And.intro good285 (And.intro good296 (And.intro good303 (And.intro good311 (And.intro good314 (And.intro good319 (And.intro good319 (And.intro good311 (And.intro good314 (And.intro good319 (And.intro good319 (And.intro good322 (True.intro))))))))))))))
def edges178 : List Edge := [⟨14,⟨1,2,4,8,16,32,64⟩,row286.ts⟩,⟨22,⟨1,2,4,16,8,32,64⟩,row286.ts⟩,⟨25,⟨1,2,4,8,16,32,64⟩,row297.ts⟩,⟨37,⟨1,4,2,8,16,32,64⟩,row311.ts⟩,⟨38,⟨1,2,4,8,16,32,64⟩,row315.ts⟩,⟨41,⟨1,2,4,8,16,32,64⟩,row320.ts⟩,⟨49,⟨1,2,4,16,8,32,64⟩,row320.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row311.ts⟩,⟨70,⟨1,4,2,8,16,64,32⟩,row315.ts⟩,⟨73,⟨1,4,2,8,16,64,32⟩,row320.ts⟩,⟨81,⟨1,4,2,16,8,64,32⟩,row320.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row323.ts⟩]
theorem orbit178 : orbit row178.ts edges178 = true := by decide +kernel
theorem good178 : Good row178.ts := close _ _ valid178 orbit178 (And.intro good286 (And.intro good286 (And.intro good297 (And.intro good311 (And.intro good315 (And.intro good320 (And.intro good320 (And.intro good311 (And.intro good315 (And.intro good320 (And.intro good320 (And.intro good323 (True.intro)))))))))))))
def edges179 : List Edge := [⟨14,⟨1,2,4,8,16,32,64⟩,row287.ts⟩,⟨22,⟨1,2,4,16,8,32,64⟩,row287.ts⟩,⟨26,⟨1,2,4,8,16,32,64⟩,row304.ts⟩,⟨37,⟨1,2,4,8,16,32,64⟩,row312.ts⟩,⟨38,⟨1,2,4,8,16,32,64⟩,row316.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row314.ts⟩,⟨69,⟨1,4,2,8,16,64,32⟩,row315.ts⟩,⟨73,⟨1,2,4,8,16,32,64⟩,row324.ts⟩,⟨81,⟨1,2,4,16,8,32,64⟩,row324.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row325.ts⟩]
theorem orbit179 : orbit row179.ts edges179 = true := by decide +kernel
theorem good179 : Good row179.ts := close _ _ valid179 orbit179 (And.intro good287 (And.intro good287 (And.intro good304 (And.intro good312 (And.intro good316 (And.intro good314 (And.intro good315 (And.intro good324 (And.intro good324 (And.intro good325 (True.intro)))))))))))
def edges180 : List Edge := [⟨14,⟨1,2,4,8,16,32,64⟩,row288.ts⟩,⟨25,⟨1,2,8,4,16,32,64⟩,row297.ts⟩,⟨26,⟨1,2,4,8,16,32,64⟩,row305.ts⟩,⟨37,⟨1,2,4,8,16,32,64⟩,row313.ts⟩,⟨41,⟨1,2,8,4,32,16,64⟩,row320.ts⟩,⟨49,⟨1,2,4,16,8,32,64⟩,row321.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row319.ts⟩,⟨69,⟨1,4,2,8,16,64,32⟩,row320.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row324.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row326.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row327.ts⟩]
theorem orbit180 : orbit row180.ts edges180 = true := by decide +kernel
theorem good180 : Good row180.ts := close _ _ valid180 orbit180 (And.intro good288 (And.intro good297 (And.intro good305 (And.intro good313 (And.intro good320 (And.intro good321 (And.intro good319 (And.intro good320 (And.intro good324 (And.intro good326 (And.intro good327 (True.intro))))))))))))
def edges181 : List Edge := [⟨25,⟨1,2,4,8,16,32,64⟩,row298.ts⟩,⟨37,⟨1,2,4,32,8,16,64⟩,row313.ts⟩,⟨38,⟨1,2,4,8,16,32,64⟩,row317.ts⟩,⟨41,⟨1,2,8,4,32,16,64⟩,row321.ts⟩,⟨49,⟨1,2,16,4,32,8,64⟩,row321.ts⟩,⟨67,⟨1,2,4,8,16,32,64⟩,row322.ts⟩,⟨69,⟨1,2,4,8,16,32,64⟩,row323.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row325.ts⟩,⟨73,⟨1,2,4,8,16,32,64⟩,row327.ts⟩,⟨81,⟨1,2,4,16,8,32,64⟩,row327.ts⟩]
theorem orbit181 : orbit row181.ts edges181 = true := by decide +kernel
theorem good181 : Good row181.ts := close _ _ valid181 orbit181 (And.intro good298 (And.intro good313 (And.intro good317 (And.intro good321 (And.intro good321 (And.intro good322 (And.intro good323 (And.intro good325 (And.intro good327 (And.intro good327 (True.intro)))))))))))
def edges182 : List Edge := [⟨14,⟨1,2,4,8,16,32,64⟩,row289.ts⟩,⟨26,⟨1,2,4,8,16,32,64⟩,row306.ts⟩,⟨28,⟨1,4,2,8,16,32,64⟩,row306.ts⟩,⟨35,⟨1,2,8,4,32,16,64⟩,row302.ts⟩,⟨37,⟨1,4,8,2,32,16,64⟩,row302.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row328.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row324.ts⟩,⟨69,⟨1,4,2,8,16,64,32⟩,row324.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row329.ts⟩]
theorem orbit182 : orbit row182.ts edges182 = true := by decide +kernel
theorem good182 : Good row182.ts := close _ _ valid182 orbit182 (And.intro good289 (And.intro good306 (And.intro good306 (And.intro good302 (And.intro good302 (And.intro good328 (And.intro good324 (And.intro good324 (And.intro good329 (True.intro))))))))))
def edges183 : List Edge := [⟨14,⟨1,2,4,8,16,32,64⟩,row290.ts⟩,⟨22,⟨1,2,4,16,8,32,64⟩,row290.ts⟩,⟨26,⟨1,2,4,8,16,32,64⟩,row307.ts⟩,⟨28,⟨1,4,2,8,16,32,64⟩,row307.ts⟩,⟨35,⟨1,2,4,8,16,32,64⟩,row316.ts⟩,⟨37,⟨1,4,2,8,16,32,64⟩,row316.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row316.ts⟩,⟨69,⟨1,4,2,8,16,64,32⟩,row316.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row330.ts⟩]
theorem orbit183 : orbit row183.ts edges183 = true := by decide +kernel
theorem good183 : Good row183.ts := close _ _ valid183 orbit183 (And.intro good290 (And.intro good290 (And.intro good307 (And.intro good307 (And.intro good316 (And.intro good316 (And.intro good316 (And.intro good316 (And.intro good330 (True.intro))))))))))
def edges184 : List Edge := [⟨35,⟨1,2,4,8,16,32,64⟩,row317.ts⟩,⟨37,⟨1,4,2,8,16,32,64⟩,row317.ts⟩,⟨41,⟨1,2,4,8,16,32,64⟩,row329.ts⟩,⟨49,⟨1,2,4,16,8,32,64⟩,row329.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row325.ts⟩,⟨69,⟨1,4,2,8,16,64,32⟩,row325.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row330.ts⟩]
theorem orbit184 : orbit row184.ts edges184 = true := by decide +kernel
theorem good184 : Good row184.ts := close _ _ valid184 orbit184 (And.intro good317 (And.intro good317 (And.intro good329 (And.intro good329 (And.intro good325 (And.intro good325 (And.intro good330 (True.intro))))))))
def edges185 : List Edge := [⟨25,⟨1,8,16,2,4,32,64⟩,row295.ts⟩,⟨26,⟨1,2,4,8,16,32,64⟩,row308.ts⟩,⟨28,⟨1,4,2,8,16,32,64⟩,row308.ts⟩,⟨35,⟨1,2,4,8,16,32,64⟩,row318.ts⟩,⟨37,⟨1,4,2,8,16,32,64⟩,row318.ts⟩,⟨38,⟨1,2,4,8,16,32,64⟩,row328.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row326.ts⟩,⟨69,⟨1,4,2,8,16,64,32⟩,row326.ts⟩,⟨73,⟨1,2,4,8,16,32,64⟩,row331.ts⟩,⟨81,⟨1,2,4,16,8,32,64⟩,row331.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row332.ts⟩]
theorem orbit185 : orbit row185.ts edges185 = true := by decide +kernel
theorem good185 : Good row185.ts := close _ _ valid185 orbit185 (And.intro good295 (And.intro good308 (And.intro good308 (And.intro good318 (And.intro good318 (And.intro good328 (And.intro good326 (And.intro good326 (And.intro good331 (And.intro good331 (And.intro good332 (True.intro))))))))))))
def edges186 : List Edge := [⟨14,⟨1,2,4,8,16,32,64⟩,row291.ts⟩,⟨25,⟨1,8,2,4,16,32,64⟩,row296.ts⟩,⟨26,⟨1,2,4,8,16,32,64⟩,row309.ts⟩,⟨28,⟨1,4,2,8,16,32,64⟩,row309.ts⟩,⟨35,⟨1,2,8,4,32,16,64⟩,row320.ts⟩,⟨37,⟨1,4,8,2,32,16,64⟩,row320.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row331.ts⟩,⟨67,⟨1,2,8,4,64,16,32⟩,row320.ts⟩,⟨69,⟨1,4,8,2,64,16,32⟩,row320.ts⟩,⟨81,⟨1,2,4,8,16,64,32⟩,row331.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row333.ts⟩]
theorem orbit186 : orbit row186.ts edges186 = true := by decide +kernel
theorem good186 : Good row186.ts := close _ _ valid186 orbit186 (And.intro good291 (And.intro good296 (And.intro good309 (And.intro good309 (And.intro good320 (And.intro good320 (And.intro good331 (And.intro good320 (And.intro good320 (And.intro good331 (And.intro good333 (True.intro))))))))))))
def edges187 : List Edge := [⟨25,⟨1,8,16,2,4,32,64⟩,row297.ts⟩,⟨26,⟨1,2,4,8,16,32,64⟩,row310.ts⟩,⟨28,⟨1,4,2,8,16,32,64⟩,row310.ts⟩,⟨35,⟨1,2,4,8,16,32,64⟩,row321.ts⟩,⟨37,⟨1,4,2,8,16,32,64⟩,row321.ts⟩,⟨49,⟨1,2,4,16,8,32,64⟩,row331.ts⟩,⟨67,⟨1,2,4,16,8,64,32⟩,row321.ts⟩,⟨69,⟨1,4,2,16,8,64,32⟩,row321.ts⟩,⟨73,⟨1,2,4,8,16,64,32⟩,row331.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row334.ts⟩]
theorem orbit187 : orbit row187.ts edges187 = true := by decide +kernel
theorem good187 : Good row187.ts := close _ _ valid187 orbit187 (And.intro good297 (And.intro good310 (And.intro good310 (And.intro good321 (And.intro good321 (And.intro good331 (And.intro good321 (And.intro good321 (And.intro good331 (And.intro good334 (True.intro)))))))))))
def edges188 : List Edge := [⟨25,⟨1,8,2,4,16,32,64⟩,row298.ts⟩,⟨35,⟨1,2,8,4,32,16,64⟩,row321.ts⟩,⟨37,⟨1,4,8,2,32,16,64⟩,row321.ts⟩,⟨38,⟨1,2,4,8,16,32,64⟩,row329.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row332.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row327.ts⟩,⟨69,⟨1,4,2,8,16,64,32⟩,row327.ts⟩,⟨73,⟨1,2,4,8,16,32,64⟩,row333.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row334.ts⟩]
theorem orbit188 : orbit row188.ts edges188 = true := by decide +kernel
theorem good188 : Good row188.ts := close _ _ valid188 orbit188 (And.intro good298 (And.intro good321 (And.intro good321 (And.intro good329 (And.intro good332 (And.intro good327 (And.intro good327 (And.intro good333 (And.intro good334 (True.intro))))))))))
def edges189 : List Edge := [⟨14,⟨2,4,1,8,16,32,64⟩,row281.ts⟩,⟨21,⟨1,4,2,16,8,32,64⟩,row280.ts⟩,⟨25,⟨1,2,8,4,16,32,64⟩,row300.ts⟩,⟨38,⟨1,2,4,8,16,32,64⟩,row335.ts⟩,⟨42,⟨1,2,4,8,16,32,64⟩,row336.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row337.ts⟩,⟨69,⟨1,2,4,8,16,32,64⟩,row338.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row339.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row340.ts⟩]
theorem orbit189 : orbit row189.ts edges189 = true := by decide +kernel
theorem good189 : Good row189.ts := close _ _ valid189 orbit189 (And.intro good281 (And.intro good280 (And.intro good300 (And.intro good335 (And.intro good336 (And.intro good337 (And.intro good338 (And.intro good339 (And.intro good340 (True.intro))))))))))
def edges190 : List Edge := [⟨14,⟨4,2,8,1,16,32,64⟩,row281.ts⟩,⟨25,⟨1,2,8,4,16,32,64⟩,row299.ts⟩,⟨26,⟨2,1,16,8,4,32,64⟩,row300.ts⟩,⟨37,⟨1,2,4,8,16,32,64⟩,row336.ts⟩,⟨38,⟨2,1,4,16,8,32,64⟩,row337.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row341.ts⟩,⟨70,⟨2,1,4,16,8,64,32⟩,row340.ts⟩,⟨74,⟨1,2,4,8,16,32,64⟩,row342.ts⟩]
theorem orbit190 : orbit row190.ts edges190 = true := by decide +kernel
theorem good190 : Good row190.ts := close _ _ valid190 orbit190 (And.intro good281 (And.intro good299 (And.intro good300 (And.intro good336 (And.intro good337 (And.intro good341 (And.intro good340 (And.intro good342 (True.intro)))))))))
def edges191 : List Edge := [⟨14,⟨2,1,4,8,16,32,64⟩,row284.ts⟩,⟨25,⟨1,2,8,4,16,32,64⟩,row301.ts⟩,⟨26,⟨2,1,16,8,4,32,64⟩,row302.ts⟩,⟨37,⟨1,2,4,8,32,16,64⟩,row301.ts⟩,⟨38,⟨2,1,32,4,8,16,64⟩,row302.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row343.ts⟩,⟨67,⟨1,2,4,8,16,32,64⟩,row344.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row345.ts⟩,⟨74,⟨1,2,8,4,32,16,64⟩,row345.ts⟩]
theorem orbit191 : orbit row191.ts edges191 = true := by decide +kernel
theorem good191 : Good row191.ts := close _ _ valid191 orbit191 (And.intro good284 (And.intro good301 (And.intro good302 (And.intro good301 (And.intro good302 (And.intro good343 (And.intro good344 (And.intro good345 (And.intro good345 (True.intro))))))))))
def edges192 : List Edge := [⟨14,⟨2,1,4,8,16,32,64⟩,row285.ts⟩,⟨21,⟨1,2,4,16,8,32,64⟩,row285.ts⟩,⟨25,⟨1,2,8,4,16,32,64⟩,row303.ts⟩,⟨26,⟨2,1,16,4,8,32,64⟩,row303.ts⟩,⟨37,⟨1,2,4,8,32,16,64⟩,row314.ts⟩,⟨38,⟨2,1,4,16,32,8,64⟩,row314.ts⟩,⟨42,⟨1,2,4,8,16,32,64⟩,row344.ts⟩,⟨49,⟨2,1,4,16,8,32,64⟩,row344.ts⟩,⟨69,⟨1,2,4,8,64,16,32⟩,row314.ts⟩,⟨70,⟨2,1,4,16,64,8,32⟩,row314.ts⟩,⟨74,⟨1,2,4,8,16,64,32⟩,row344.ts⟩,⟨81,⟨2,1,4,16,8,64,32⟩,row344.ts⟩]
theorem orbit192 : orbit row192.ts edges192 = true := by decide +kernel
theorem good192 : Good row192.ts := close _ _ valid192 orbit192 (And.intro good285 (And.intro good285 (And.intro good303 (And.intro good303 (And.intro good314 (And.intro good314 (And.intro good344 (And.intro good344 (And.intro good314 (And.intro good314 (And.intro good344 (And.intro good344 (True.intro)))))))))))))
def edges193 : List Edge := [⟨14,⟨2,1,4,8,16,32,64⟩,row287.ts⟩,⟨21,⟨1,2,4,16,8,32,64⟩,row286.ts⟩,⟨25,⟨1,2,8,4,16,32,64⟩,row305.ts⟩,⟨37,⟨1,2,4,8,32,16,64⟩,row315.ts⟩,⟨38,⟨2,1,4,16,32,8,64⟩,row316.ts⟩,⟨49,⟨2,1,4,16,8,32,64⟩,row345.ts⟩,⟨67,⟨1,2,4,8,64,16,32⟩,row314.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row346.ts⟩,⟨74,⟨1,2,4,8,16,32,64⟩,row347.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row348.ts⟩]
theorem orbit193 : orbit row193.ts edges193 = true := by decide +kernel
theorem good193 : Good row193.ts := close _ _ valid193 orbit193 (And.intro good287 (And.intro good286 (And.intro good305 (And.intro good315 (And.intro good316 (And.intro good345 (And.intro good314 (And.intro good346 (And.intro good347 (And.intro good348 (True.intro)))))))))))
def edges194 : List Edge := [⟨14,⟨2,1,4,8,16,32,64⟩,row288.ts⟩,⟨25,⟨1,2,8,4,16,32,64⟩,row304.ts⟩,⟨26,⟨2,1,16,8,4,32,64⟩,row305.ts⟩,⟨38,⟨2,1,4,16,32,8,64⟩,row317.ts⟩,⟨42,⟨1,2,8,4,32,16,64⟩,row345.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row344.ts⟩,⟨69,⟨1,2,4,8,16,32,64⟩,row347.ts⟩,⟨70,⟨2,1,4,16,8,32,64⟩,row348.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row349.ts⟩]
theorem orbit194 : orbit row194.ts edges194 = true := by decide +kernel
theorem good194 : Good row194.ts := close _ _ valid194 orbit194 (And.intro good288 (And.intro good304 (And.intro good305 (And.intro good317 (And.intro good345 (And.intro good344 (And.intro good347 (And.intro good348 (And.intro good349 (True.intro))))))))))
def edges195 : List Edge := [⟨14,⟨2,4,1,8,16,32,64⟩,row283.ts⟩,⟨21,⟨1,4,2,16,8,32,64⟩,row283.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row335.ts⟩,⟨35,⟨1,2,4,32,8,16,64⟩,row283.ts⟩,⟨42,⟨1,4,2,8,32,16,64⟩,row335.ts⟩,⟨49,⟨2,4,1,16,32,8,64⟩,row335.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row346.ts⟩,⟨69,⟨1,4,2,8,32,64,16⟩,row346.ts⟩,⟨70,⟨2,4,1,16,32,64,8⟩,row346.ts⟩]
theorem orbit195 : orbit row195.ts edges195 = true := by decide +kernel
theorem good195 : Good row195.ts := close _ _ valid195 orbit195 (And.intro good283 (And.intro good283 (And.intro good335 (And.intro good283 (And.intro good335 (And.intro good335 (And.intro good346 (And.intro good346 (And.intro good346 (True.intro))))))))))
def edges196 : List Edge := [⟨14,⟨2,1,4,8,16,32,64⟩,row289.ts⟩,⟨25,⟨1,2,8,4,16,32,64⟩,row306.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row336.ts⟩,⟨35,⟨1,2,4,8,32,16,64⟩,row301.ts⟩,⟨38,⟨1,4,2,8,32,16,64⟩,row335.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row350.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row347.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row351.ts⟩]
theorem orbit196 : orbit row196.ts edges196 = true := by decide +kernel
theorem good196 : Good row196.ts := close _ _ valid196 orbit196 (And.intro good289 (And.intro good306 (And.intro good336 (And.intro good301 (And.intro good335 (And.intro good350 (And.intro good347 (And.intro good351 (True.intro)))))))))
def edges197 : List Edge := [⟨21,⟨1,4,2,16,8,32,64⟩,row284.ts⟩,⟨25,⟨1,2,8,4,16,32,64⟩,row308.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row337.ts⟩,⟨35,⟨1,2,32,4,16,8,64⟩,row302.ts⟩,⟨38,⟨2,4,1,16,32,8,64⟩,row335.ts⟩,⟨42,⟨1,2,4,8,16,32,64⟩,row350.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row348.ts⟩,⟨69,⟨1,2,4,8,16,32,64⟩,row352.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row353.ts⟩]
theorem orbit197 : orbit row197.ts edges197 = true := by decide +kernel
theorem good197 : Good row197.ts := close _ _ valid197 orbit197 (And.intro good284 (And.intro good308 (And.intro good337 (And.intro good302 (And.intro good335 (And.intro good350 (And.intro good348 (And.intro good352 (And.intro good353 (True.intro))))))))))
def edges198 : List Edge := [⟨14,⟨2,1,4,8,16,32,64⟩,row290.ts⟩,⟨21,⟨1,4,2,16,8,32,64⟩,row285.ts⟩,⟨25,⟨1,2,8,4,16,32,64⟩,row309.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row338.ts⟩,⟨35,⟨1,2,4,8,32,16,64⟩,row315.ts⟩,⟨38,⟨1,4,2,8,32,64,16⟩,row346.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row352.ts⟩,⟨67,⟨1,2,4,8,64,16,32⟩,row315.ts⟩,⟨70,⟨1,4,2,8,64,32,16⟩,row346.ts⟩,⟨81,⟨1,2,4,8,16,64,32⟩,row352.ts⟩]
theorem orbit198 : orbit row198.ts edges198 = true := by decide +kernel
theorem good198 : Good row198.ts := close _ _ valid198 orbit198 (And.intro good290 (And.intro good285 (And.intro good309 (And.intro good338 (And.intro good315 (And.intro good346 (And.intro good352 (And.intro good315 (And.intro good346 (And.intro good352 (True.intro)))))))))))
def edges199 : List Edge := [⟨14,⟨2,4,1,8,16,64,32⟩,row287.ts⟩,⟨21,⟨1,4,2,16,8,32,64⟩,row287.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row339.ts⟩,⟨35,⟨1,2,4,8,32,16,64⟩,row316.ts⟩,⟨38,⟨2,4,1,16,32,64,8⟩,row346.ts⟩,⟨42,⟨1,2,4,8,16,32,64⟩,row351.ts⟩,⟨67,⟨2,1,4,16,64,8,32⟩,row316.ts⟩,⟨69,⟨1,4,2,8,64,32,16⟩,row346.ts⟩,⟨81,⟨2,1,4,16,8,64,32⟩,row351.ts⟩]
theorem orbit199 : orbit row199.ts edges199 = true := by decide +kernel
theorem good199 : Good row199.ts := close _ _ valid199 orbit199 (And.intro good287 (And.intro good287 (And.intro good339 (And.intro good316 (And.intro good346 (And.intro good351 (And.intro good316 (And.intro good346 (And.intro good351 (True.intro))))))))))
def edges200 : List Edge := [⟨21,⟨1,4,2,16,8,32,64⟩,row288.ts⟩,⟨25,⟨1,2,8,4,16,32,64⟩,row310.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row340.ts⟩,⟨35,⟨1,2,4,8,32,16,64⟩,row317.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row353.ts⟩,⟨67,⟨2,1,4,16,8,64,32⟩,row345.ts⟩,⟨69,⟨1,2,4,8,16,64,32⟩,row352.ts⟩,⟨70,⟨2,1,4,16,8,64,32⟩,row351.ts⟩]
theorem orbit200 : orbit row200.ts edges200 = true := by decide +kernel
theorem good200 : Good row200.ts := close _ _ valid200 orbit200 (And.intro good288 (And.intro good310 (And.intro good340 (And.intro good317 (And.intro good353 (And.intro good345 (And.intro good352 (And.intro good351 (True.intro)))))))))
def edges201 : List Edge := [⟨25,⟨1,2,8,16,4,32,64⟩,row306.ts⟩,⟨26,⟨2,1,16,8,4,32,64⟩,row306.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row341.ts⟩,⟨35,⟨1,2,4,8,16,32,64⟩,row343.ts⟩,⟨37,⟨1,2,4,8,16,32,64⟩,row350.ts⟩,⟨38,⟨2,1,4,16,8,32,64⟩,row350.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row349.ts⟩]
theorem orbit201 : orbit row201.ts edges201 = true := by decide +kernel
theorem good201 : Good row201.ts := close _ _ valid201 orbit201 (And.intro good306 (And.intro good306 (And.intro good341 (And.intro good343 (And.intro good350 (And.intro good350 (And.intro good349 (True.intro))))))))
def edges202 : List Edge := [⟨14,⟨2,1,4,8,16,32,64⟩,row291.ts⟩,⟨25,⟨1,2,8,4,16,32,64⟩,row307.ts⟩,⟨26,⟨2,1,16,8,4,32,64⟩,row309.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row342.ts⟩,⟨35,⟨1,2,8,4,32,16,64⟩,row345.ts⟩,⟨38,⟨2,1,4,16,8,32,64⟩,row353.ts⟩,⟨67,⟨1,2,8,4,64,16,32⟩,row345.ts⟩,⟨70,⟨2,1,4,16,8,64,32⟩,row353.ts⟩]
theorem orbit202 : orbit row202.ts edges202 = true := by decide +kernel
theorem good202 : Good row202.ts := close _ _ valid202 orbit202 (And.intro good291 (And.intro good307 (And.intro good309 (And.intro good342 (And.intro good345 (And.intro good353 (And.intro good345 (And.intro good353 (True.intro)))))))))
def edges203 : List Edge := [⟨14,⟨1,2,4,8,16,32,64⟩,row292.ts⟩,⟨22,⟨1,2,4,8,16,32,64⟩,row336.ts⟩,⟨25,⟨1,8,2,4,16,32,64⟩,row306.ts⟩,⟨38,⟨1,4,2,8,32,16,64⟩,row336.ts⟩,⟨41,⟨1,8,4,2,32,16,64⟩,row306.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row354.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row355.ts⟩,⟨73,⟨1,2,4,8,16,32,64⟩,row356.ts⟩]
theorem orbit203 : orbit row203.ts edges203 = true := by decide +kernel
theorem good203 : Good row203.ts := close _ _ valid203 orbit203 (And.intro good292 (And.intro good336 (And.intro good306 (And.intro good336 (And.intro good306 (And.intro good354 (And.intro good355 (And.intro good356 (True.intro)))))))))
def edges204 : List Edge := [⟨21,⟨1,4,2,16,8,32,64⟩,row302.ts⟩,⟨22,⟨1,2,4,8,16,32,64⟩,row337.ts⟩,⟨25,⟨1,8,2,4,16,32,64⟩,row308.ts⟩,⟨38,⟨1,4,2,8,32,16,64⟩,row350.ts⟩,⟨41,⟨1,4,8,2,32,16,64⟩,row328.ts⟩,⟨42,⟨1,2,4,8,16,32,64⟩,row354.ts⟩,⟨69,⟨1,2,4,8,16,32,64⟩,row357.ts⟩,⟨73,⟨1,2,4,8,16,32,64⟩,row358.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row359.ts⟩]
theorem orbit204 : orbit row204.ts edges204 = true := by decide +kernel
theorem good204 : Good row204.ts := close _ _ valid204 orbit204 (And.intro good302 (And.intro good337 (And.intro good308 (And.intro good350 (And.intro good328 (And.intro good354 (And.intro good357 (And.intro good358 (And.intro good359 (True.intro))))))))))
def edges205 : List Edge := [⟨14,⟨1,2,4,8,16,32,64⟩,row293.ts⟩,⟨21,⟨1,4,2,8,16,32,64⟩,row303.ts⟩,⟨22,⟨1,2,4,8,16,32,64⟩,row338.ts⟩,⟨25,⟨1,8,2,4,16,32,64⟩,row309.ts⟩,⟨38,⟨1,4,2,8,32,64,16⟩,row347.ts⟩,⟨41,⟨1,4,8,2,32,64,16⟩,row324.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row357.ts⟩,⟨70,⟨1,4,2,8,64,32,16⟩,row347.ts⟩,⟨73,⟨1,4,8,2,64,32,16⟩,row324.ts⟩,⟨81,⟨1,2,4,8,16,64,32⟩,row357.ts⟩]
theorem orbit205 : orbit row205.ts edges205 = true := by decide +kernel
theorem good205 : Good row205.ts := close _ _ valid205 orbit205 (And.intro good293 (And.intro good303 (And.intro good338 (And.intro good309 (And.intro good347 (And.intro good324 (And.intro good357 (And.intro good347 (And.intro good324 (And.intro good357 (True.intro)))))))))))
def edges206 : List Edge := [⟨14,⟨1,2,4,8,16,32,64⟩,row294.ts⟩,⟨21,⟨1,4,2,8,16,32,64⟩,row304.ts⟩,⟨22,⟨1,2,4,8,16,32,64⟩,row339.ts⟩,⟨38,⟨1,4,2,8,32,16,64⟩,row351.ts⟩,⟨42,⟨1,2,4,8,16,32,64⟩,row355.ts⟩,⟨69,⟨1,4,2,8,64,32,16⟩,row347.ts⟩,⟨73,⟨1,2,8,4,16,64,32⟩,row356.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row360.ts⟩]
theorem orbit206 : orbit row206.ts edges206 = true := by decide +kernel
theorem good206 : Good row206.ts := close _ _ valid206 orbit206 (And.intro good294 (And.intro good304 (And.intro good339 (And.intro good351 (And.intro good355 (And.intro good347 (And.intro good356 (And.intro good360 (True.intro)))))))))
def edges207 : List Edge := [⟨14,⟨4,8,1,2,16,32,64⟩,row294.ts⟩,⟨21,⟨1,4,2,8,16,32,64⟩,row305.ts⟩,⟨25,⟨1,8,2,4,16,64,32⟩,row305.ts⟩,⟨41,⟨1,8,4,2,32,64,16⟩,row324.ts⟩,⟨42,⟨1,2,4,8,16,32,64⟩,row356.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row358.ts⟩,⟨69,⟨1,4,8,2,64,32,16⟩,row324.ts⟩,⟨70,⟨1,2,8,4,16,64,32⟩,row356.ts⟩,⟨81,⟨1,2,8,4,16,64,32⟩,row358.ts⟩]
theorem orbit207 : orbit row207.ts edges207 = true := by decide +kernel
theorem good207 : Good row207.ts := close _ _ valid207 orbit207 (And.intro good294 (And.intro good305 (And.intro good305 (And.intro good324 (And.intro good356 (And.intro good358 (And.intro good324 (And.intro good356 (And.intro good358 (True.intro))))))))))
def edges208 : List Edge := [⟨21,⟨1,4,2,16,8,32,64⟩,row305.ts⟩,⟨22,⟨1,2,4,8,16,32,64⟩,row340.ts⟩,⟨25,⟨1,8,2,4,16,32,64⟩,row310.ts⟩,⟨41,⟨1,4,8,2,32,16,64⟩,row329.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row359.ts⟩,⟨69,⟨1,2,4,8,16,64,32⟩,row357.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row360.ts⟩,⟨73,⟨1,2,8,4,16,64,32⟩,row358.ts⟩]
theorem orbit208 : orbit row208.ts edges208 = true := by decide +kernel
theorem good208 : Good row208.ts := close _ _ valid208 orbit208 (And.intro good305 (And.intro good340 (And.intro good310 (And.intro good329 (And.intro good359 (And.intro good357 (And.intro good360 (And.intro good358 (True.intro)))))))))
def edges209 : List Edge := [⟨14,⟨2,4,8,1,32,16,64⟩,row289.ts⟩,⟨22,⟨2,1,4,16,8,32,64⟩,row337.ts⟩,⟨26,⟨2,1,8,16,4,32,64⟩,row337.ts⟩,⟨37,⟨1,4,2,8,32,16,64⟩,row336.ts⟩,⟨41,⟨1,8,2,4,32,16,64⟩,row336.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row361.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row362.ts⟩,⟨74,⟨1,2,8,4,16,32,64⟩,row362.ts⟩]
theorem orbit209 : orbit row209.ts edges209 = true := by decide +kernel
theorem good209 : Good row209.ts := close _ _ valid209 orbit209 (And.intro good289 (And.intro good337 (And.intro good337 (And.intro good336 (And.intro good336 (And.intro good361 (And.intro good362 (And.intro good362 (True.intro)))))))))
def edges210 : List Edge := [⟨21,⟨1,4,2,16,8,32,64⟩,row306.ts⟩,⟨22,⟨2,1,4,16,8,32,64⟩,row336.ts⟩,⟨26,⟨1,2,8,4,16,32,64⟩,row341.ts⟩,⟨37,⟨1,4,2,8,32,16,64⟩,row350.ts⟩,⟨41,⟨1,2,8,4,16,32,64⟩,row354.ts⟩,⟨42,⟨1,2,4,8,16,32,64⟩,row361.ts⟩,⟨69,⟨1,2,4,8,16,64,32⟩,row360.ts⟩]
theorem orbit210 : orbit row210.ts edges210 = true := by decide +kernel
theorem good210 : Good row210.ts := close _ _ valid210 orbit210 (And.intro good306 (And.intro good336 (And.intro good341 (And.intro good350 (And.intro good354 (And.intro good361 (And.intro good360 (True.intro))))))))
def edges211 : List Edge := [⟨14,⟨2,1,4,8,16,32,64⟩,row293.ts⟩,⟨21,⟨1,4,2,8,16,32,64⟩,row307.ts⟩,⟨22,⟨2,1,4,16,8,32,64⟩,row338.ts⟩,⟨26,⟨1,2,8,4,16,32,64⟩,row342.ts⟩,⟨37,⟨1,4,2,8,32,16,64⟩,row351.ts⟩,⟨42,⟨1,2,4,8,16,32,64⟩,row362.ts⟩,⟨69,⟨1,4,2,8,64,16,32⟩,row351.ts⟩,⟨74,⟨1,2,4,8,16,64,32⟩,row362.ts⟩]
theorem orbit211 : orbit row211.ts edges211 = true := by decide +kernel
theorem good211 : Good row211.ts := close _ _ valid211 orbit211 (And.intro good293 (And.intro good307 (And.intro good338 (And.intro good342 (And.intro good351 (And.intro good362 (And.intro good351 (And.intro good362 (True.intro)))))))))
def edges212 : List Edge := [⟨14,⟨4,8,2,1,16,32,64⟩,row294.ts⟩,⟨22,⟨2,1,4,16,8,32,64⟩,row340.ts⟩,⟨26,⟨2,1,8,16,4,64,32⟩,row340.ts⟩,⟨41,⟨1,2,8,4,16,32,64⟩,row355.ts⟩,⟨42,⟨1,2,8,4,16,32,64⟩,row362.ts⟩,⟨69,⟨1,2,4,8,16,64,32⟩,row355.ts⟩,⟨70,⟨1,2,4,8,16,64,32⟩,row362.ts⟩]
theorem orbit212 : orbit row212.ts edges212 = true := by decide +kernel
theorem good212 : Good row212.ts := close _ _ valid212 orbit212 (And.intro good294 (And.intro good340 (And.intro good340 (And.intro good355 (And.intro good362 (And.intro good355 (And.intro good362 (True.intro))))))))
def edges213 : List Edge := [⟨21,⟨1,4,2,16,8,32,64⟩,row309.ts⟩,⟨22,⟨2,1,4,16,8,32,64⟩,row342.ts⟩,⟨25,⟨1,8,2,16,4,32,64⟩,row309.ts⟩,⟨26,⟨2,1,8,16,4,32,64⟩,row342.ts⟩,⟨37,⟨1,2,4,8,16,32,64⟩,row359.ts⟩,⟨41,⟨1,2,8,4,16,32,64⟩,row359.ts⟩,⟨69,⟨1,2,4,8,16,64,32⟩,row359.ts⟩,⟨73,⟨1,2,8,4,16,64,32⟩,row359.ts⟩]
theorem orbit213 : orbit row213.ts edges213 = true := by decide +kernel
theorem good213 : Good row213.ts := close _ _ valid213 orbit213 (And.intro good309 (And.intro good342 (And.intro good309 (And.intro good342 (And.intro good359 (And.intro good359 (And.intro good359 (And.intro good359 (True.intro)))))))))
def edges214 : List Edge := [⟨21,⟨1,2,4,16,8,32,64⟩,row319.ts⟩,⟨22,⟨2,1,4,16,8,32,64⟩,row344.ts⟩,⟨25,⟨1,2,8,16,4,32,64⟩,row319.ts⟩,⟨26,⟨2,1,8,16,4,32,64⟩,row344.ts⟩,⟨37,⟨1,2,4,32,8,16,64⟩,row319.ts⟩,⟨38,⟨2,1,4,32,8,16,64⟩,row344.ts⟩,⟨41,⟨1,2,8,32,4,16,64⟩,row319.ts⟩,⟨42,⟨2,1,8,32,4,16,64⟩,row344.ts⟩,⟨69,⟨1,2,4,8,64,16,32⟩,row322.ts⟩,⟨73,⟨1,2,8,4,64,16,32⟩,row322.ts⟩,⟨81,⟨1,2,16,32,64,4,8⟩,row322.ts⟩,⟨97,⟨1,2,32,16,64,4,8⟩,row322.ts⟩]
theorem orbit214 : orbit row214.ts edges214 = true := by decide +kernel
theorem good214 : Good row214.ts := close _ _ valid214 orbit214 (And.intro good319 (And.intro good344 (And.intro good319 (And.intro good344 (And.intro good319 (And.intro good344 (And.intro good319 (And.intro good344 (And.intro good322 (And.intro good322 (And.intro good322 (And.intro good322 (True.intro)))))))))))))
def edges215 : List Edge := [⟨21,⟨1,2,4,16,8,32,64⟩,row320.ts⟩,⟨22,⟨2,1,4,16,8,32,64⟩,row345.ts⟩,⟨25,⟨1,2,8,16,4,32,64⟩,row321.ts⟩,⟨37,⟨1,2,4,32,8,16,64⟩,row320.ts⟩,⟨38,⟨2,1,4,32,8,16,64⟩,row345.ts⟩,⟨41,⟨1,2,8,32,4,16,64⟩,row321.ts⟩,⟨67,⟨1,2,4,8,64,16,32⟩,row322.ts⟩,⟨73,⟨1,4,8,2,64,16,32⟩,row333.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row363.ts⟩,⟨97,⟨1,2,4,8,32,16,64⟩,row363.ts⟩]
theorem orbit215 : orbit row215.ts edges215 = true := by decide +kernel
theorem good215 : Good row215.ts := close _ _ valid215 orbit215 (And.intro good320 (And.intro good345 (And.intro good321 (And.intro good320 (And.intro good345 (And.intro good321 (And.intro good322 (And.intro good333 (And.intro good363 (And.intro good363 (True.intro)))))))))))
def edges216 : List Edge := [⟨21,⟨1,4,2,16,8,64,32⟩,row320.ts⟩,⟨22,⟨1,2,4,8,16,32,64⟩,row348.ts⟩,⟨25,⟨1,2,8,4,16,32,64⟩,row326.ts⟩,⟨37,⟨1,2,4,8,32,16,64⟩,row323.ts⟩,⟨41,⟨1,2,8,4,32,16,64⟩,row327.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row363.ts⟩,⟨67,⟨1,2,4,64,8,16,32⟩,row319.ts⟩,⟨70,⟨1,4,2,8,64,16,32⟩,row352.ts⟩,⟨73,⟨1,4,8,2,64,16,32⟩,row331.ts⟩,⟨74,⟨1,4,2,8,64,16,32⟩,row357.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row364.ts⟩]
theorem orbit216 : orbit row216.ts edges216 = true := by decide +kernel
theorem good216 : Good row216.ts := close _ _ valid216 orbit216 (And.intro good320 (And.intro good348 (And.intro good326 (And.intro good323 (And.intro good327 (And.intro good363 (And.intro good319 (And.intro good352 (And.intro good331 (And.intro good357 (And.intro good364 (True.intro))))))))))))
def edges217 : List Edge := [⟨14,⟨2,4,8,1,64,16,32⟩,row291.ts⟩,⟨22,⟨2,1,4,16,8,32,64⟩,row348.ts⟩,⟨26,⟨2,1,8,16,4,32,64⟩,row348.ts⟩,⟨38,⟨2,1,4,32,8,16,64⟩,row348.ts⟩,⟨42,⟨2,1,8,32,4,16,64⟩,row348.ts⟩,⟨67,⟨2,1,64,4,8,16,32⟩,row303.ts⟩,⟨69,⟨1,4,2,8,64,16,32⟩,row338.ts⟩,⟨73,⟨1,8,2,4,64,16,32⟩,row338.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row365.ts⟩,⟨97,⟨1,2,4,8,32,16,64⟩,row365.ts⟩]
theorem orbit217 : orbit row217.ts edges217 = true := by decide +kernel
theorem good217 : Good row217.ts := close _ _ valid217 orbit217 (And.intro good291 (And.intro good348 (And.intro good348 (And.intro good348 (And.intro good348 (And.intro good303 (And.intro good338 (And.intro good338 (And.intro good365 (And.intro good365 (True.intro)))))))))))
def edges218 : List Edge := [⟨21,⟨1,2,4,16,8,32,64⟩,row324.ts⟩,⟨22,⟨2,1,4,16,8,32,64⟩,row347.ts⟩,⟨26,⟨1,2,8,4,16,32,64⟩,row349.ts⟩,⟨37,⟨1,2,4,8,32,16,64⟩,row325.ts⟩,⟨67,⟨2,1,4,64,8,16,32⟩,row344.ts⟩,⟨69,⟨1,4,2,8,64,16,32⟩,row352.ts⟩,⟨73,⟨1,8,2,4,64,16,32⟩,row357.ts⟩,⟨74,⟨1,2,4,8,16,32,64⟩,row365.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row366.ts⟩]
theorem orbit218 : orbit row218.ts edges218 = true := by decide +kernel
theorem good218 : Good row218.ts := close _ _ valid218 orbit218 (And.intro good324 (And.intro good347 (And.intro good349 (And.intro good325 (And.intro good344 (And.intro good352 (And.intro good357 (And.intro good365 (And.intro good366 (True.intro))))))))))
def edges219 : List Edge := [⟨21,⟨1,2,4,16,8,32,64⟩,row327.ts⟩,⟨25,⟨1,2,8,16,4,32,64⟩,row327.ts⟩,⟨37,⟨1,2,4,32,8,16,64⟩,row327.ts⟩,⟨41,⟨1,2,8,32,4,16,64⟩,row327.ts⟩,⟨49,⟨1,16,32,2,64,4,8⟩,row333.ts⟩,⟨67,⟨1,2,64,16,32,4,8⟩,row322.ts⟩,⟨69,⟨1,2,4,8,16,32,64⟩,row364.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row366.ts⟩,⟨73,⟨1,2,8,4,16,32,64⟩,row364.ts⟩,⟨74,⟨1,2,8,4,16,32,64⟩,row366.ts⟩]
theorem orbit219 : orbit row219.ts edges219 = true := by decide +kernel
theorem good219 : Good row219.ts := close _ _ valid219 orbit219 (And.intro good327 (And.intro good327 (And.intro good327 (And.intro good327 (And.intro good333 (And.intro good322 (And.intro good364 (And.intro good366 (And.intro good364 (And.intro good366 (True.intro)))))))))))
def edges220 : List Edge := [⟨21,⟨1,4,2,16,8,32,64⟩,row321.ts⟩,⟨25,⟨1,8,2,4,16,64,32⟩,row326.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row358.ts⟩,⟨35,⟨1,2,4,32,8,16,64⟩,row321.ts⟩,⟨41,⟨1,8,4,2,32,64,16⟩,row326.ts⟩,⟨42,⟨1,4,2,8,32,16,64⟩,row358.ts⟩,⟨67,⟨1,2,8,4,64,16,32⟩,row327.ts⟩,⟨69,⟨1,4,8,2,64,32,16⟩,row327.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row367.ts⟩,⟨97,⟨1,4,2,8,32,16,64⟩,row367.ts⟩]
theorem orbit220 : orbit row220.ts edges220 = true := by decide +kernel
theorem good220 : Good row220.ts := close _ _ valid220 orbit220 (And.intro good321 (And.intro good326 (And.intro good358 (And.intro good321 (And.intro good326 (And.intro good358 (And.intro good327 (And.intro good327 (And.intro good367 (And.intro good367 (True.intro)))))))))))
def edges221 : List Edge := [⟨21,⟨1,4,16,2,32,8,64⟩,row320.ts⟩,⟨22,⟨1,2,4,8,16,32,64⟩,row353.ts⟩,⟨25,⟨1,2,8,16,4,32,64⟩,row331.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row359.ts⟩,⟨35,⟨1,2,32,4,16,8,64⟩,row321.ts⟩,⟨41,⟨1,4,8,2,32,16,64⟩,row332.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row363.ts⟩,⟨69,⟨1,4,2,8,32,64,16⟩,row364.ts⟩,⟨73,⟨1,2,4,8,16,32,64⟩,row367.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row368.ts⟩]
theorem orbit221 : orbit row221.ts edges221 = true := by decide +kernel
theorem good221 : Good row221.ts := close _ _ valid221 orbit221 (And.intro good320 (And.intro good353 (And.intro good331 (And.intro good359 (And.intro good321 (And.intro good332 (And.intro good363 (And.intro good364 (And.intro good367 (And.intro good368 (True.intro)))))))))))
def edges222 : List Edge := [⟨21,⟨1,4,2,16,8,32,64⟩,row324.ts⟩,⟨22,⟨2,1,4,16,8,64,32⟩,row351.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row360.ts⟩,⟨35,⟨1,2,4,8,32,16,64⟩,row325.ts⟩,⟨67,⟨2,1,4,64,8,16,32⟩,row345.ts⟩,⟨69,⟨1,4,2,8,64,32,16⟩,row348.ts⟩,⟨73,⟨1,8,2,4,64,16,32⟩,row358.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row369.ts⟩]
theorem orbit222 : orbit row222.ts edges222 = true := by decide +kernel
theorem good222 : Good row222.ts := close _ _ valid222 orbit222 (And.intro good324 (And.intro good351 (And.intro good360 (And.intro good325 (And.intro good345 (And.intro good348 (And.intro good358 (And.intro good369 (True.intro)))))))))
def edges223 : List Edge := [⟨21,⟨1,4,2,16,8,32,64⟩,row327.ts⟩,⟨25,⟨1,2,8,4,16,32,64⟩,row334.ts⟩,⟨35,⟨1,2,4,32,8,16,64⟩,row327.ts⟩,⟨41,⟨1,4,8,2,32,16,64⟩,row334.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row368.ts⟩,⟨67,⟨1,2,4,8,64,16,32⟩,row363.ts⟩,⟨69,⟨1,4,2,8,64,32,16⟩,row363.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row369.ts⟩,⟨73,⟨1,8,2,4,64,16,32⟩,row367.ts⟩]
theorem orbit223 : orbit row223.ts edges223 = true := by decide +kernel
theorem good223 : Good row223.ts := close _ _ valid223 orbit223 (And.intro good327 (And.intro good334 (And.intro good327 (And.intro good334 (And.intro good368 (And.intro good363 (And.intro good363 (And.intro good369 (And.intro good367 (True.intro))))))))))
def edges224 : List Edge := [⟨22,⟨2,1,4,16,8,32,64⟩,row350.ts⟩,⟨26,⟨2,1,8,16,4,32,64⟩,row350.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row361.ts⟩,⟨35,⟨2,1,32,4,8,16,64⟩,row301.ts⟩,⟨37,⟨1,4,2,8,32,16,64⟩,row337.ts⟩,⟨41,⟨1,8,2,4,32,16,64⟩,row337.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row365.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row370.ts⟩]
theorem orbit224 : orbit row224.ts edges224 = true := by decide +kernel
theorem good224 : Good row224.ts := close _ _ valid224 orbit224 (And.intro good350 (And.intro good350 (And.intro good361 (And.intro good301 (And.intro good337 (And.intro good337 (And.intro good365 (And.intro good370 (True.intro)))))))))
def edges225 : List Edge := [⟨14,⟨2,4,8,1,32,64,16⟩,row288.ts⟩,⟨22,⟨2,1,4,16,8,32,64⟩,row352.ts⟩,⟨26,⟨2,1,8,16,4,32,64⟩,row353.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row362.ts⟩,⟨35,⟨2,1,32,4,8,16,64⟩,row305.ts⟩,⟨37,⟨1,4,2,8,32,16,64⟩,row339.ts⟩,⟨67,⟨2,1,4,64,8,16,32⟩,row348.ts⟩,⟨74,⟨1,2,4,8,16,32,64⟩,row371.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row372.ts⟩]
theorem orbit225 : orbit row225.ts edges225 = true := by decide +kernel
theorem good225 : Good row225.ts := close _ _ valid225 orbit225 (And.intro good288 (And.intro good352 (And.intro good353 (And.intro good362 (And.intro good305 (And.intro good339 (And.intro good348 (And.intro good371 (And.intro good372 (True.intro))))))))))
def edges226 : List Edge := [⟨35,⟨2,1,32,4,8,16,64⟩,row304.ts⟩,⟨37,⟨1,4,2,8,32,16,64⟩,row340.ts⟩,⟨41,⟨1,8,2,4,32,16,64⟩,row340.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row370.ts⟩,⟨67,⟨1,2,4,8,64,16,32⟩,row365.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row372.ts⟩,⟨74,⟨1,2,8,4,16,32,64⟩,row372.ts⟩]
theorem orbit226 : orbit row226.ts edges226 = true := by decide +kernel
theorem good226 : Good row226.ts := close _ _ valid226 orbit226 (And.intro good304 (And.intro good340 (And.intro good340 (And.intro good370 (And.intro good365 (And.intro good372 (And.intro good372 (True.intro))))))))
def edges227 : List Edge := [⟨21,⟨1,2,4,16,8,32,64⟩,row329.ts⟩,⟨35,⟨2,1,32,4,16,8,64⟩,row345.ts⟩,⟨37,⟨1,4,2,8,32,16,64⟩,row353.ts⟩,⟨41,⟨1,8,2,4,32,16,64⟩,row359.ts⟩,⟨42,⟨1,2,4,8,16,32,64⟩,row370.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row366.ts⟩,⟨69,⟨1,2,4,8,16,64,32⟩,row369.ts⟩]
theorem orbit227 : orbit row227.ts edges227 = true := by decide +kernel
theorem good227 : Good row227.ts := close _ _ valid227 orbit227 (And.intro good329 (And.intro good345 (And.intro good353 (And.intro good359 (And.intro good370 (And.intro good366 (And.intro good369 (True.intro))))))))
def edges228 : List Edge := [⟨21,⟨1,2,4,8,16,32,64⟩,row330.ts⟩,⟨35,⟨2,1,4,32,8,16,64⟩,row347.ts⟩,⟨37,⟨4,1,2,32,8,64,16⟩,row351.ts⟩,⟨42,⟨1,2,4,8,16,32,64⟩,row372.ts⟩,⟨67,⟨2,1,4,64,8,16,32⟩,row347.ts⟩,⟨69,⟨4,1,2,64,8,32,16⟩,row351.ts⟩,⟨74,⟨1,2,4,8,16,64,32⟩,row372.ts⟩]
theorem orbit228 : orbit row228.ts edges228 = true := by decide +kernel
theorem good228 : Good row228.ts := close _ _ valid228 orbit228 (And.intro good330 (And.intro good347 (And.intro good351 (And.intro good372 (And.intro good347 (And.intro good351 (And.intro good372 (True.intro))))))))
def edges229 : List Edge := [⟨35,⟨1,2,4,8,32,16,64⟩,row349.ts⟩,⟨41,⟨1,8,2,4,32,16,64⟩,row360.ts⟩,⟨42,⟨1,2,8,4,16,32,64⟩,row372.ts⟩,⟨67,⟨1,2,8,4,64,16,32⟩,row349.ts⟩,⟨69,⟨1,4,2,8,64,16,32⟩,row360.ts⟩,⟨70,⟨1,2,4,8,16,64,32⟩,row372.ts⟩]
theorem orbit229 : orbit row229.ts edges229 = true := by decide +kernel
theorem good229 : Good row229.ts := close _ _ valid229 orbit229 (And.intro good349 (And.intro good360 (And.intro good372 (And.intro good349 (And.intro good360 (And.intro good372 (True.intro)))))))
def edges230 : List Edge := [⟨21,⟨1,2,4,16,8,32,64⟩,row333.ts⟩,⟨25,⟨1,2,8,16,4,32,64⟩,row333.ts⟩,⟨35,⟨1,16,32,2,64,4,8⟩,row333.ts⟩,⟨37,⟨1,2,4,8,16,32,64⟩,row368.ts⟩,⟨41,⟨1,2,8,4,16,32,64⟩,row368.ts⟩,⟨67,⟨1,16,64,2,32,4,8⟩,row333.ts⟩,⟨69,⟨1,2,4,8,16,64,32⟩,row368.ts⟩,⟨73,⟨1,2,8,4,16,64,32⟩,row368.ts⟩]
theorem orbit230 : orbit row230.ts edges230 = true := by decide +kernel
theorem good230 : Good row230.ts := close _ _ valid230 orbit230 (And.intro good333 (And.intro good333 (And.intro good333 (And.intro good368 (And.intro good368 (And.intro good333 (And.intro good368 (And.intro good368 (True.intro)))))))))
def edges231 : List Edge := [⟨14,⟨2,4,8,1,16,32,64⟩,row277.ts⟩,⟨19,⟨2,1,16,4,8,32,64⟩,row300.ts⟩,⟨21,⟨4,1,16,2,8,32,64⟩,row300.ts⟩,⟨42,⟨1,2,4,8,16,32,64⟩,row373.ts⟩,⟨44,⟨1,4,2,8,16,32,64⟩,row373.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row374.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row375.ts⟩,⟨74,⟨1,2,4,8,16,32,64⟩,row376.ts⟩,⟨76,⟨1,4,2,8,16,32,64⟩,row376.ts⟩]
theorem orbit231 : orbit row231.ts edges231 = true := by decide +kernel
theorem good231 : Good row231.ts := close _ _ valid231 orbit231 (And.intro good277 (And.intro good300 (And.intro good300 (And.intro good373 (And.intro good373 (And.intro good374 (And.intro good375 (And.intro good376 (And.intro good376 (True.intro))))))))))
def edges232 : List Edge := [⟨19,⟨2,1,16,4,8,32,64⟩,row299.ts⟩,⟨21,⟨4,1,16,2,8,32,64⟩,row299.ts⟩,⟨25,⟨8,1,16,2,4,32,64⟩,row299.ts⟩,⟨38,⟨1,2,4,8,16,32,64⟩,row374.ts⟩,⟨42,⟨1,2,8,4,16,32,64⟩,row374.ts⟩,⟨44,⟨1,4,8,2,16,32,64⟩,row374.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row377.ts⟩]
theorem orbit232 : orbit row232.ts edges232 = true := by decide +kernel
theorem good232 : Good row232.ts := close _ _ valid232 orbit232 (And.intro good299 (And.intro good299 (And.intro good299 (And.intro good374 (And.intro good374 (And.intro good374 (And.intro good377 (True.intro))))))))
def edges233 : List Edge := [⟨14,⟨2,4,8,1,16,32,64⟩,row282.ts⟩,⟨19,⟨2,1,16,4,8,32,64⟩,row308.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row373.ts⟩,⟨35,⟨2,1,32,4,8,16,64⟩,row308.ts⟩,⟨44,⟨1,2,4,8,32,16,64⟩,row373.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row378.ts⟩,⟨67,⟨1,2,4,8,64,16,32⟩,row371.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row379.ts⟩,⟨74,⟨1,2,8,4,16,32,64⟩,row379.ts⟩,⟨76,⟨1,2,4,8,16,32,64⟩,row380.ts⟩]
theorem orbit233 : orbit row233.ts edges233 = true := by decide +kernel
theorem good233 : Good row233.ts := close _ _ valid233 orbit233 (And.intro good282 (And.intro good308 (And.intro good373 (And.intro good308 (And.intro good373 (And.intro good378 (And.intro good371 (And.intro good379 (And.intro good379 (And.intro good380 (True.intro)))))))))))
def edges234 : List Edge := [⟨14,⟨2,4,8,1,16,32,64⟩,row283.ts⟩,⟨21,⟨4,1,2,16,8,32,64⟩,row337.ts⟩,⟨28,⟨1,4,2,8,16,32,64⟩,row373.ts⟩,⟨35,⟨2,1,4,32,8,16,64⟩,row337.ts⟩,⟨42,⟨1,2,4,8,32,16,64⟩,row373.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row381.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row382.ts⟩,⟨74,⟨1,2,4,8,16,32,64⟩,row383.ts⟩,⟨76,⟨1,4,2,8,32,16,64⟩,row383.ts⟩]
theorem orbit234 : orbit row234.ts edges234 = true := by decide +kernel
theorem good234 : Good row234.ts := close _ _ valid234 orbit234 (And.intro good283 (And.intro good337 (And.intro good373 (And.intro good337 (And.intro good373 (And.intro good381 (And.intro good382 (And.intro good383 (And.intro good383 (True.intro))))))))))
def edges235 : List Edge := [⟨19,⟨2,1,16,4,8,32,64⟩,row306.ts⟩,⟨21,⟨4,1,2,16,8,32,64⟩,row336.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row374.ts⟩,⟨35,⟨2,1,4,32,8,16,64⟩,row350.ts⟩,⟨42,⟨1,2,4,8,16,32,64⟩,row378.ts⟩,⟨44,⟨1,2,4,8,16,32,64⟩,row381.ts⟩,⟨67,⟨1,2,4,8,64,16,32⟩,row372.ts⟩]
theorem orbit235 : orbit row235.ts edges235 = true := by decide +kernel
theorem good235 : Good row235.ts := close _ _ valid235 orbit235 (And.intro good306 (And.intro good336 (And.intro good374 (And.intro good350 (And.intro good378 (And.intro good381 (And.intro good372 (True.intro))))))))
def edges236 : List Edge := [⟨14,⟨2,4,8,1,16,32,64⟩,row285.ts⟩,⟨19,⟨2,1,16,4,8,32,64⟩,row309.ts⟩,⟨21,⟨4,1,2,16,8,32,64⟩,row338.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row375.ts⟩,⟨35,⟨2,1,4,32,8,16,64⟩,row352.ts⟩,⟨42,⟨1,2,4,8,16,32,64⟩,row379.ts⟩,⟨44,⟨1,2,4,8,16,32,64⟩,row382.ts⟩,⟨67,⟨2,1,4,64,8,16,32⟩,row352.ts⟩,⟨74,⟨1,2,4,8,16,64,32⟩,row379.ts⟩,⟨76,⟨1,2,4,8,16,64,32⟩,row382.ts⟩]
theorem orbit236 : orbit row236.ts edges236 = true := by decide +kernel
theorem good236 : Good row236.ts := close _ _ valid236 orbit236 (And.intro good285 (And.intro good309 (And.intro good338 (And.intro good375 (And.intro good352 (And.intro good379 (And.intro good382 (And.intro good352 (And.intro good379 (And.intro good382 (True.intro)))))))))))
def edges237 : List Edge := [⟨14,⟨2,4,8,1,16,32,64⟩,row286.ts⟩,⟨19,⟨2,1,16,4,8,32,64⟩,row310.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row376.ts⟩,⟨35,⟨2,1,4,32,8,16,64⟩,row353.ts⟩,⟨42,⟨1,2,8,4,16,32,64⟩,row379.ts⟩,⟨44,⟨1,2,4,8,16,32,64⟩,row383.ts⟩,⟨67,⟨2,1,8,64,4,16,32⟩,row353.ts⟩,⟨70,⟨1,2,4,8,16,64,32⟩,row379.ts⟩,⟨76,⟨1,2,8,4,16,64,32⟩,row383.ts⟩]
theorem orbit237 : orbit row237.ts edges237 = true := by decide +kernel
theorem good237 : Good row237.ts := close _ _ valid237 orbit237 (And.intro good286 (And.intro good310 (And.intro good376 (And.intro good353 (And.intro good379 (And.intro good383 (And.intro good353 (And.intro good379 (And.intro good383 (True.intro))))))))))
def edges238 : List Edge := [⟨14,⟨2,4,8,1,16,32,64⟩,row287.ts⟩,⟨21,⟨4,1,2,16,8,32,64⟩,row340.ts⟩,⟨28,⟨1,4,2,8,16,32,64⟩,row376.ts⟩,⟨42,⟨1,2,4,8,16,32,64⟩,row380.ts⟩,⟨44,⟨1,4,2,8,32,16,64⟩,row383.ts⟩,⟨67,⟨1,2,4,8,64,16,32⟩,row362.ts⟩,⟨70,⟨1,2,4,8,16,64,32⟩,row382.ts⟩,⟨74,⟨1,2,8,4,16,64,32⟩,row383.ts⟩]
theorem orbit238 : orbit row238.ts edges238 = true := by decide +kernel
theorem good238 : Good row238.ts := close _ _ valid238 orbit238 (And.intro good287 (And.intro good340 (And.intro good376 (And.intro good380 (And.intro good383 (And.intro good362 (And.intro good382 (And.intro good383 (True.intro)))))))))
def edges239 : List Edge := [⟨21,⟨1,4,2,8,16,32,64⟩,row341.ts⟩,⟨25,⟨1,8,2,4,16,32,64⟩,row341.ts⟩,⟨28,⟨1,4,8,2,16,32,64⟩,row374.ts⟩,⟨35,⟨1,2,4,8,32,16,64⟩,row361.ts⟩,⟨38,⟨1,2,4,8,16,32,64⟩,row381.ts⟩,⟨42,⟨1,2,8,4,16,32,64⟩,row381.ts⟩]
theorem orbit239 : orbit row239.ts edges239 = true := by decide +kernel
theorem good239 : Good row239.ts := close _ _ valid239 orbit239 (And.intro good341 (And.intro good341 (And.intro good374 (And.intro good361 (And.intro good381 (And.intro good381 (True.intro)))))))
def edges240 : List Edge := [⟨14,⟨2,4,8,1,16,32,64⟩,row290.ts⟩,⟨21,⟨1,4,2,8,16,32,64⟩,row342.ts⟩,⟨25,⟨1,8,2,4,16,32,64⟩,row342.ts⟩,⟨28,⟨1,4,8,2,16,32,64⟩,row375.ts⟩,⟨38,⟨1,4,2,8,32,16,64⟩,row383.ts⟩,⟨42,⟨1,8,2,4,32,16,64⟩,row383.ts⟩,⟨70,⟨1,4,2,8,64,16,32⟩,row383.ts⟩,⟨74,⟨1,8,2,4,64,16,32⟩,row383.ts⟩]
theorem orbit240 : orbit row240.ts edges240 = true := by decide +kernel
theorem good240 : Good row240.ts := close _ _ valid240 orbit240 (And.intro good290 (And.intro good342 (And.intro good342 (And.intro good375 (And.intro good383 (And.intro good383 (And.intro good383 (And.intro good383 (True.intro)))))))))
def edges241 : List Edge := [⟨19,⟨2,1,16,4,8,32,64⟩,row307.ts⟩,⟨21,⟨4,1,2,16,8,32,64⟩,row342.ts⟩,⟨25,⟨8,1,2,16,4,32,64⟩,row342.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row377.ts⟩,⟨35,⟨1,2,4,8,32,16,64⟩,row370.ts⟩,⟨67,⟨1,2,4,8,64,16,32⟩,row370.ts⟩]
theorem orbit241 : orbit row241.ts edges241 = true := by decide +kernel
theorem good241 : Good row241.ts := close _ _ valid241 orbit241 (And.intro good307 (And.intro good342 (And.intro good342 (And.intro good377 (And.intro good370 (And.intro good370 (True.intro)))))))
def edges242 : List Edge := [⟨13,⟨1,4,8,2,32,16,64⟩,row328.ts⟩,⟨21,⟨1,4,16,2,32,8,64⟩,row328.ts⟩,⟨25,⟨1,8,16,2,32,4,64⟩,row328.ts⟩,⟨38,⟨4,1,2,32,8,16,64⟩,row378.ts⟩,⟨42,⟨8,1,2,32,4,16,64⟩,row378.ts⟩,⟨50,⟨16,1,2,32,4,8,64⟩,row378.ts⟩,⟨69,⟨1,2,4,8,16,32,64⟩,row384.ts⟩,⟨73,⟨1,2,8,4,16,32,64⟩,row384.ts⟩,⟨81,⟨1,2,16,4,8,32,64⟩,row384.ts⟩]
theorem orbit242 : orbit row242.ts edges242 = true := by decide +kernel
theorem good242 : Good row242.ts := close _ _ valid242 orbit242 (And.intro good328 (And.intro good328 (And.intro good328 (And.intro good378 (And.intro good378 (And.intro good378 (And.intro good384 (And.intro good384 (And.intro good384 (True.intro))))))))))
def edges243 : List Edge := [⟨14,⟨2,1,4,8,16,32,64⟩,row361.ts⟩,⟨21,⟨1,2,4,16,8,32,64⟩,row354.ts⟩,⟨25,⟨1,2,8,16,4,32,64⟩,row354.ts⟩,⟨38,⟨4,1,2,32,8,16,64⟩,row381.ts⟩,⟨42,⟨8,1,2,32,4,16,64⟩,row381.ts⟩,⟨49,⟨16,1,2,32,4,8,64⟩,row378.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row385.ts⟩]
theorem orbit243 : orbit row243.ts edges243 = true := by decide +kernel
theorem good243 : Good row243.ts := close _ _ valid243 orbit243 (And.intro good361 (And.intro good354 (And.intro good354 (And.intro good381 (And.intro good381 (And.intro good378 (And.intro good385 (True.intro))))))))
def edges244 : List Edge := [⟨13,⟨1,4,8,2,32,64,16⟩,row324.ts⟩,⟨14,⟨2,1,4,8,16,32,64⟩,row362.ts⟩,⟨21,⟨1,2,4,16,8,32,64⟩,row357.ts⟩,⟨25,⟨1,2,8,16,4,32,64⟩,row359.ts⟩,⟨38,⟨4,1,2,32,64,8,16⟩,row372.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row384.ts⟩,⟨73,⟨1,2,4,8,16,32,64⟩,row386.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row387.ts⟩]
theorem orbit244 : orbit row244.ts edges244 = true := by decide +kernel
theorem good244 : Good row244.ts := close _ _ valid244 orbit244 (And.intro good324 (And.intro good362 (And.intro good357 (And.intro good359 (And.intro good372 (And.intro good384 (And.intro good386 (And.intro good387 (True.intro)))))))))
def edges245 : List Edge := [⟨13,⟨1,4,8,2,32,16,64⟩,row329.ts⟩,⟨21,⟨1,2,4,16,8,32,64⟩,row358.ts⟩,⟨25,⟨1,2,8,16,4,32,64⟩,row358.ts⟩,⟨49,⟨1,2,16,4,8,32,64⟩,row384.ts⟩,⟨50,⟨1,2,4,8,16,32,64⟩,row385.ts⟩,⟨69,⟨1,2,4,8,16,32,64⟩,row387.ts⟩,⟨73,⟨1,2,8,4,16,32,64⟩,row387.ts⟩]
theorem orbit245 : orbit row245.ts edges245 = true := by decide +kernel
theorem good245 : Good row245.ts := close _ _ valid245 orbit245 (And.intro good329 (And.intro good358 (And.intro good358 (And.intro good384 (And.intro good385 (And.intro good387 (And.intro good387 (True.intro))))))))
def edges246 : List Edge := [⟨13,⟨1,2,4,8,16,32,64⟩,row355.ts⟩,⟨14,⟨2,1,8,4,16,32,64⟩,row356.ts⟩,⟨22,⟨2,1,4,16,8,64,32⟩,row360.ts⟩,⟨38,⟨4,2,1,32,64,8,16⟩,row372.ts⟩,⟨50,⟨2,1,8,16,4,32,64⟩,row385.ts⟩,⟨73,⟨1,2,4,8,16,32,64⟩,row388.ts⟩]
theorem orbit246 : orbit row246.ts edges246 = true := by decide +kernel
theorem good246 : Good row246.ts := close _ _ valid246 orbit246 (And.intro good355 (And.intro good356 (And.intro good360 (And.intro good372 (And.intro good385 (And.intro good388 (True.intro)))))))
def edges247 : List Edge := [⟨13,⟨1,4,8,2,64,16,32⟩,row331.ts⟩,⟨21,⟨1,4,16,2,64,8,32⟩,row331.ts⟩,⟨25,⟨1,8,16,2,64,4,32⟩,row331.ts⟩,⟨37,⟨1,2,4,32,8,16,64⟩,row364.ts⟩,⟨41,⟨1,2,8,32,4,16,64⟩,row364.ts⟩,⟨49,⟨1,2,16,32,4,8,64⟩,row364.ts⟩,⟨67,⟨1,2,64,4,8,16,32⟩,row311.ts⟩,⟨70,⟨4,1,2,64,8,16,32⟩,row379.ts⟩,⟨74,⟨8,1,2,64,4,16,32⟩,row379.ts⟩,⟨82,⟨16,1,2,64,4,8,32⟩,row379.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row389.ts⟩,⟨98,⟨1,2,4,8,16,32,64⟩,row390.ts⟩]
theorem orbit247 : orbit row247.ts edges247 = true := by decide +kernel
theorem good247 : Good row247.ts := close _ _ valid247 orbit247 (And.intro good331 (And.intro good331 (And.intro good331 (And.intro good364 (And.intro good364 (And.intro good364 (And.intro good311 (And.intro good379 (And.intro good379 (And.intro good379 (And.intro good389 (And.intro good390 (True.intro)))))))))))))
def edges248 : List Edge := [⟨14,⟨2,1,4,8,16,32,64⟩,row365.ts⟩,⟨21,⟨1,4,2,16,64,8,32⟩,row357.ts⟩,⟨25,⟨1,8,2,16,64,4,32⟩,row357.ts⟩,⟨49,⟨1,2,16,32,4,8,64⟩,row366.ts⟩,⟨67,⟨1,2,64,4,8,16,32⟩,row314.ts⟩,⟨70,⟨4,1,2,64,8,16,32⟩,row382.ts⟩,⟨74,⟨8,1,2,64,4,16,32⟩,row382.ts⟩,⟨81,⟨16,1,2,64,4,8,32⟩,row379.ts⟩,⟨97,⟨1,2,4,8,32,16,64⟩,row390.ts⟩,⟨98,⟨1,2,4,8,16,32,64⟩,row391.ts⟩]
theorem orbit248 : orbit row248.ts edges248 = true := by decide +kernel
theorem good248 : Good row248.ts := close _ _ valid248 orbit248 (And.intro good365 (And.intro good357 (And.intro good357 (And.intro good366 (And.intro good314 (And.intro good382 (And.intro good382 (And.intro good379 (And.intro good390 (And.intro good391 (True.intro)))))))))))
def edges249 : List Edge := [⟨13,⟨1,4,8,2,32,64,16⟩,row326.ts⟩,⟨21,⟨1,4,16,2,32,64,8⟩,row326.ts⟩,⟨25,⟨1,8,16,2,32,4,64⟩,row332.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row384.ts⟩,⟨35,⟨1,2,32,4,8,16,64⟩,row313.ts⟩,⟨38,⟨4,1,2,32,64,8,16⟩,row371.ts⟩,⟨67,⟨1,2,4,64,8,16,32⟩,row364.ts⟩,⟨73,⟨1,2,4,8,16,32,64⟩,row392.ts⟩,⟨81,⟨1,2,4,16,8,32,64⟩,row392.ts⟩,⟨97,⟨1,32,4,64,8,16,2⟩,row364.ts⟩,⟨98,⟨1,4,2,32,64,8,16⟩,row386.ts⟩]
theorem orbit249 : orbit row249.ts edges249 = true := by decide +kernel
theorem good249 : Good row249.ts := close _ _ valid249 orbit249 (And.intro good326 (And.intro good326 (And.intro good332 (And.intro good384 (And.intro good313 (And.intro good371 (And.intro good364 (And.intro good392 (And.intro good392 (And.intro good364 (And.intro good386 (True.intro))))))))))))
def edges250 : List Edge := [⟨35,⟨1,2,32,4,8,16,64⟩,row312.ts⟩,⟨38,⟨4,1,2,32,8,16,64⟩,row380.ts⟩,⟨42,⟨8,1,2,32,4,16,64⟩,row380.ts⟩,⟨50,⟨16,1,2,32,4,8,64⟩,row380.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row390.ts⟩,⟨69,⟨1,4,2,32,64,8,16⟩,row386.ts⟩,⟨73,⟨1,8,2,32,64,4,16⟩,row386.ts⟩,⟨81,⟨1,16,2,32,64,4,8⟩,row386.ts⟩,⟨97,⟨1,32,4,8,16,64,2⟩,row390.ts⟩]
theorem orbit250 : orbit row250.ts edges250 = true := by decide +kernel
theorem good250 : Good row250.ts := close _ _ valid250 orbit250 (And.intro good312 (And.intro good380 (And.intro good380 (And.intro good380 (And.intro good390 (And.intro good386 (And.intro good386 (And.intro good386 (And.intro good390 (True.intro))))))))))
def edges251 : List Edge := [⟨21,⟨1,4,2,16,32,8,64⟩,row358.ts⟩,⟨25,⟨1,8,2,16,32,4,64⟩,row358.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row385.ts⟩,⟨35,⟨1,2,32,4,8,16,64⟩,row317.ts⟩,⟨49,⟨16,1,2,32,64,4,8⟩,row371.ts⟩,⟨67,⟨1,2,16,64,4,8,32⟩,row366.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row393.ts⟩,⟨98,⟨1,2,4,8,16,32,64⟩,row394.ts⟩]
theorem orbit251 : orbit row251.ts edges251 = true := by decide +kernel
theorem good251 : Good row251.ts := close _ _ valid251 orbit251 (And.intro good358 (And.intro good358 (And.intro good385 (And.intro good317 (And.intro good371 (And.intro good366 (And.intro good393 (And.intro good394 (True.intro)))))))))
def edges252 : List Edge := [⟨21,⟨1,4,2,16,32,8,64⟩,row359.ts⟩,⟨25,⟨1,8,2,16,32,4,64⟩,row359.ts⟩,⟨35,⟨1,2,32,4,8,16,64⟩,row315.ts⟩,⟨38,⟨4,1,2,32,8,16,64⟩,row383.ts⟩,⟨42,⟨8,1,2,32,4,16,64⟩,row383.ts⟩,⟨49,⟨16,1,32,2,4,8,64⟩,row379.ts⟩,⟨67,⟨1,2,4,8,64,16,32⟩,row390.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row393.ts⟩,⟨98,⟨1,2,4,8,16,32,64⟩,row395.ts⟩]
theorem orbit252 : orbit row252.ts edges252 = true := by decide +kernel
theorem good252 : Good row252.ts := close _ _ valid252 orbit252 (And.intro good359 (And.intro good359 (And.intro good315 (And.intro good383 (And.intro good383 (And.intro good379 (And.intro good390 (And.intro good393 (And.intro good395 (True.intro))))))))))
def edges253 : List Edge := [⟨14,⟨2,1,4,8,16,32,64⟩,row370.ts⟩,⟨35,⟨1,2,32,4,8,16,64⟩,row316.ts⟩,⟨38,⟨4,2,1,32,16,8,64⟩,row383.ts⟩,⟨42,⟨8,2,1,32,16,4,64⟩,row383.ts⟩,⟨49,⟨16,1,2,32,4,8,64⟩,row380.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row391.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row394.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row395.ts⟩]
theorem orbit253 : orbit row253.ts edges253 = true := by decide +kernel
theorem good253 : Good row253.ts := close _ _ valid253 orbit253 (And.intro good370 (And.intro good316 (And.intro good383 (And.intro good383 (And.intro good380 (And.intro good391 (And.intro good394 (And.intro good395 (True.intro)))))))))
def edges254 : List Edge := [⟨13,⟨1,4,8,2,32,64,16⟩,row327.ts⟩,⟨21,⟨1,4,16,2,64,32,8⟩,row327.ts⟩,⟨25,⟨1,2,8,16,4,32,64⟩,row367.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row387.ts⟩,⟨35,⟨1,2,32,4,8,16,64⟩,row327.ts⟩,⟨49,⟨1,2,4,16,8,32,64⟩,row392.ts⟩,⟨67,⟨1,2,64,4,16,8,32⟩,row327.ts⟩,⟨73,⟨1,2,4,8,16,64,32⟩,row392.ts⟩,⟨97,⟨1,4,32,64,2,8,16⟩,row367.ts⟩,⟨98,⟨1,4,2,32,64,8,16⟩,row387.ts⟩]
theorem orbit254 : orbit row254.ts edges254 = true := by decide +kernel
theorem good254 : Good row254.ts := close _ _ valid254 orbit254 (And.intro good327 (And.intro good327 (And.intro good367 (And.intro good387 (And.intro good327 (And.intro good392 (And.intro good327 (And.intro good392 (And.intro good367 (And.intro good387 (True.intro)))))))))))
def edges255 : List Edge := [⟨13,⟨1,4,8,2,32,16,64⟩,row334.ts⟩,⟨21,⟨1,4,2,16,32,8,64⟩,row367.ts⟩,⟨25,⟨1,8,2,16,32,4,64⟩,row367.ts⟩,⟨35,⟨1,2,32,4,8,16,64⟩,row323.ts⟩,⟨49,⟨1,32,16,64,4,8,2⟩,row364.ts⟩,⟨50,⟨1,2,4,8,16,32,64⟩,row393.ts⟩,⟨67,⟨1,2,64,16,4,8,32⟩,row364.ts⟩,⟨69,⟨1,4,32,64,2,8,16⟩,row367.ts⟩,⟨73,⟨1,8,32,64,2,4,16⟩,row367.ts⟩,⟨98,⟨1,32,4,8,64,2,16⟩,row393.ts⟩]
theorem orbit255 : orbit row255.ts edges255 = true := by decide +kernel
theorem good255 : Good row255.ts := close _ _ valid255 orbit255 (And.intro good334 (And.intro good367 (And.intro good367 (And.intro good323 (And.intro good364 (And.intro good393 (And.intro good364 (And.intro good367 (And.intro good367 (And.intro good393 (True.intro)))))))))))
def edges256 : List Edge := [⟨35,⟨1,2,32,4,8,16,64⟩,row325.ts⟩,⟨49,⟨1,16,2,32,64,4,8⟩,row386.ts⟩,⟨50,⟨1,2,4,8,16,32,64⟩,row394.ts⟩,⟨67,⟨1,2,64,16,4,8,32⟩,row366.ts⟩,⟨69,⟨1,4,2,32,64,8,16⟩,row387.ts⟩,⟨73,⟨1,8,2,32,64,4,16⟩,row387.ts⟩,⟨97,⟨1,32,4,8,64,2,16⟩,row393.ts⟩]
theorem orbit256 : orbit row256.ts edges256 = true := by decide +kernel
theorem good256 : Good row256.ts := close _ _ valid256 orbit256 (And.intro good325 (And.intro good386 (And.intro good394 (And.intro good366 (And.intro good387 (And.intro good387 (And.intro good393 (True.intro))))))))
def edges257 : List Edge := [⟨13,⟨1,4,8,2,32,64,16⟩,row356.ts⟩,⟨14,⟨2,4,8,1,64,32,16⟩,row356.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row388.ts⟩,⟨35,⟨1,2,32,4,8,16,64⟩,row349.ts⟩,⟨67,⟨1,2,64,8,4,16,32⟩,row349.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row396.ts⟩,⟨98,⟨2,1,4,8,16,64,32⟩,row396.ts⟩]
theorem orbit257 : orbit row257.ts edges257 = true := by decide +kernel
theorem good257 : Good row257.ts := close _ _ valid257 orbit257 (And.intro good356 (And.intro good356 (And.intro good388 (And.intro good349 (And.intro good349 (And.intro good396 (And.intro good396 (True.intro))))))))
def edges258 : List Edge := [⟨13,⟨1,4,2,8,32,16,64⟩,row360.ts⟩,⟨35,⟨1,2,32,4,8,16,64⟩,row347.ts⟩,⟨38,⟨4,2,1,32,64,8,16⟩,row362.ts⟩,⟨50,⟨2,1,8,16,4,32,64⟩,row394.ts⟩,⟨67,⟨2,1,4,64,8,16,32⟩,row365.ts⟩,⟨73,⟨1,2,4,8,16,32,64⟩,row396.ts⟩,⟨98,⟨1,2,4,8,16,32,64⟩,row397.ts⟩]
theorem orbit258 : orbit row258.ts edges258 = true := by decide +kernel
theorem good258 : Good row258.ts := close _ _ valid258 orbit258 (And.intro good360 (And.intro good347 (And.intro good362 (And.intro good394 (And.intro good365 (And.intro good396 (And.intro good397 (True.intro))))))))
def edges259 : List Edge := [⟨14,⟨2,8,4,1,32,64,16⟩,row358.ts⟩,⟨22,⟨2,1,4,16,8,64,32⟩,row369.ts⟩,⟨35,⟨2,1,32,8,4,16,64⟩,row348.ts⟩,⟨38,⟨2,4,32,64,1,8,16⟩,row353.ts⟩,⟨50,⟨2,1,8,16,4,32,64⟩,row393.ts⟩,⟨67,⟨2,64,1,4,32,8,16⟩,row357.ts⟩,⟨73,⟨2,1,4,8,16,64,32⟩,row396.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row397.ts⟩]
theorem orbit259 : orbit row259.ts edges259 = true := by decide +kernel
theorem good259 : Good row259.ts := close _ _ valid259 orbit259 (And.intro good358 (And.intro good369 (And.intro good348 (And.intro good353 (And.intro good393 (And.intro good357 (And.intro good396 (And.intro good397 (True.intro)))))))))
def edges260 : List Edge := [⟨35,⟨1,2,32,4,8,16,64⟩,row346.ts⟩,⟨38,⟨4,2,32,1,8,64,16⟩,row383.ts⟩,⟨41,⟨8,1,32,2,4,64,16⟩,row383.ts⟩,⟨49,⟨1,2,4,16,8,32,64⟩,row395.ts⟩,⟨50,⟨2,1,8,16,4,32,64⟩,row395.ts⟩,⟨67,⟨64,1,2,32,4,8,16⟩,row382.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row397.ts⟩,⟨73,⟨2,1,8,4,16,32,64⟩,row397.ts⟩]
theorem orbit260 : orbit row260.ts edges260 = true := by decide +kernel
theorem good260 : Good row260.ts := close _ _ valid260 orbit260 (And.intro good346 (And.intro good383 (And.intro good383 (And.intro good395 (And.intro good395 (And.intro good382 (And.intro good397 (And.intro good397 (True.intro)))))))))
def edges261 : List Edge := [⟨35,⟨1,32,2,4,64,8,16⟩,row338.ts⟩,⟨38,⟨4,2,32,1,64,8,16⟩,row342.ts⟩,⟨42,⟨1,2,4,8,16,32,64⟩,row397.ts⟩,⟨50,⟨1,2,4,16,8,32,64⟩,row397.ts⟩,⟨67,⟨2,64,1,4,32,8,16⟩,row338.ts⟩,⟨69,⟨4,1,64,2,32,8,16⟩,row342.ts⟩,⟨73,⟨2,1,4,8,16,64,32⟩,row397.ts⟩,⟨81,⟨2,1,4,16,8,64,32⟩,row397.ts⟩]
theorem orbit261 : orbit row261.ts edges261 = true := by decide +kernel
theorem good261 : Good row261.ts := close _ _ valid261 orbit261 (And.intro good338 (And.intro good342 (And.intro good397 (And.intro good397 (And.intro good338 (And.intro good342 (And.intro good397 (And.intro good397 (True.intro)))))))))
def edges262 : List Edge := [⟨35,⟨1,32,2,4,64,8,16⟩,row352.ts⟩,⟨41,⟨1,8,32,64,2,4,16⟩,row359.ts⟩,⟨42,⟨2,1,8,4,16,32,64⟩,row397.ts⟩,⟨49,⟨1,32,4,16,64,2,8⟩,row393.ts⟩,⟨67,⟨1,64,2,8,32,4,16⟩,row352.ts⟩,⟨69,⟨1,4,64,32,2,8,16⟩,row359.ts⟩,⟨70,⟨2,1,4,8,16,64,32⟩,row397.ts⟩,⟨81,⟨1,64,8,16,32,2,4⟩,row393.ts⟩]
theorem orbit262 : orbit row262.ts edges262 = true := by decide +kernel
theorem good262 : Good row262.ts := close _ _ valid262 orbit262 (And.intro good352 (And.intro good359 (And.intro good397 (And.intro good393 (And.intro good352 (And.intro good359 (And.intro good397 (And.intro good393 (True.intro)))))))))
def edges263 : List Edge := [⟨35,⟨1,2,4,8,32,16,64⟩,row385.ts⟩,⟨37,⟨1,4,2,16,32,8,64⟩,row385.ts⟩,⟨41,⟨1,8,2,16,32,4,64⟩,row385.ts⟩,⟨49,⟨1,16,4,8,32,2,64⟩,row385.ts⟩]
theorem orbit263 : orbit row263.ts edges263 = true := by decide +kernel
theorem good263 : Good row263.ts := close _ _ valid263 orbit263 (And.intro good385 (And.intro good385 (And.intro good385 (And.intro good385 (True.intro)))))
def edges264 : List Edge := [⟨13,⟨1,4,8,2,16,32,64⟩,row330.ts⟩,⟨37,⟨1,4,2,16,32,8,64⟩,row394.ts⟩,⟨41,⟨1,8,2,16,32,4,64⟩,row394.ts⟩,⟨69,⟨1,4,2,16,64,8,32⟩,row394.ts⟩,⟨73,⟨1,8,2,16,64,4,32⟩,row394.ts⟩]
theorem orbit264 : orbit row264.ts edges264 = true := by decide +kernel
theorem good264 : Good row264.ts := close _ _ valid264 orbit264 (And.intro good330 (And.intro good394 (And.intro good394 (And.intro good394 (And.intro good394 (True.intro))))))
def edges265 : List Edge := [⟨13,⟨1,4,8,2,16,32,64⟩,row336.ts⟩,⟨14,⟨2,8,4,1,16,32,64⟩,row336.ts⟩,⟨19,⟨1,2,16,4,8,32,64⟩,row341.ts⟩,⟨44,⟨1,2,4,8,16,32,64⟩,row398.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row399.ts⟩,⟨50,⟨2,1,8,4,16,32,64⟩,row399.ts⟩,⟨76,⟨1,2,4,8,16,32,64⟩,row400.ts⟩]
theorem orbit265 : orbit row265.ts edges265 = true := by decide +kernel
theorem good265 : Good row265.ts := close _ _ valid265 orbit265 (And.intro good336 (And.intro good336 (And.intro good341 (And.intro good398 (And.intro good399 (And.intro good399 (And.intro good400 (True.intro))))))))
def edges266 : List Edge := [⟨13,⟨4,1,8,16,2,32,64⟩,row337.ts⟩,⟨14,⟨2,8,4,1,16,32,64⟩,row335.ts⟩,⟨22,⟨4,16,2,1,8,32,64⟩,row337.ts⟩,⟨41,⟨1,2,4,8,16,32,64⟩,row398.ts⟩,⟨49,⟨4,1,16,2,8,32,64⟩,row399.ts⟩,⟨50,⟨8,16,2,4,1,32,64⟩,row398.ts⟩,⟨70,⟨2,4,1,32,64,8,16⟩,row397.ts⟩,⟨76,⟨8,4,16,32,64,2,1⟩,row397.ts⟩]
theorem orbit266 : orbit row266.ts edges266 = true := by decide +kernel
theorem good266 : Good row266.ts := close _ _ valid266 orbit266 (And.intro good337 (And.intro good335 (And.intro good337 (And.intro good398 (And.intro good399 (And.intro good398 (And.intro good397 (And.intro good397 (True.intro)))))))))
def edges267 : List Edge := [⟨13,⟨4,1,8,16,2,64,32⟩,row340.ts⟩,⟨14,⟨2,8,4,1,16,32,64⟩,row339.ts⟩,⟨22,⟨4,16,2,1,8,32,64⟩,row340.ts⟩,⟨41,⟨1,2,4,8,16,32,64⟩,row400.ts⟩,⟨44,⟨8,4,16,32,64,2,1⟩,row397.ts⟩,⟨70,⟨2,4,1,64,32,8,16⟩,row397.ts⟩,⟨82,⟨8,16,2,4,1,64,32⟩,row400.ts⟩]
theorem orbit267 : orbit row267.ts edges267 = true := by decide +kernel
theorem good267 : Good row267.ts := close _ _ valid267 orbit267 (And.intro good340 (And.intro good339 (And.intro good340 (And.intro good400 (And.intro good397 (And.intro good397 (And.intro good400 (True.intro))))))))
def edges268 : List Edge := [⟨13,⟨1,4,8,2,16,32,64⟩,row354.ts⟩,⟨19,⟨1,2,16,4,8,32,64⟩,row350.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row399.ts⟩,⟨35,⟨1,2,32,8,4,16,64⟩,row350.ts⟩,⟨44,⟨1,2,8,4,32,16,64⟩,row399.ts⟩,⟨50,⟨16,32,1,2,4,8,64⟩,row398.ts⟩,⟨67,⟨1,2,4,8,64,16,32⟩,row396.ts⟩]
theorem orbit268 : orbit row268.ts edges268 = true := by decide +kernel
theorem good268 : Good row268.ts := close _ _ valid268 orbit268 (And.intro good354 (And.intro good350 (And.intro good399 (And.intro good350 (And.intro good399 (And.intro good398 (And.intro good396 (True.intro))))))))
def edges269 : List Edge := [⟨13,⟨1,4,8,2,16,32,64⟩,row355.ts⟩,⟨14,⟨2,4,8,1,32,16,64⟩,row355.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row400.ts⟩,⟨44,⟨1,2,8,4,32,16,64⟩,row400.ts⟩,⟨67,⟨1,2,4,8,64,16,32⟩,row388.ts⟩]
theorem orbit269 : orbit row269.ts edges269 = true := by decide +kernel
theorem good269 : Good row269.ts := close _ _ valid269 orbit269 (And.intro good355 (And.intro good355 (And.intro good400 (And.intro good400 (And.intro good388 (True.intro))))))
def edges270 : List Edge := [⟨13,⟨1,4,2,8,16,32,64⟩,row361.ts⟩,⟨22,⟨4,2,1,16,32,8,64⟩,row361.ts⟩,⟨28,⟨4,1,16,2,8,32,64⟩,row399.ts⟩,⟨35,⟨2,1,4,32,8,16,64⟩,row361.ts⟩,⟨41,⟨1,2,8,4,32,16,64⟩,row399.ts⟩,⟨50,⟨2,4,32,1,16,8,64⟩,row399.ts⟩]
theorem orbit270 : orbit row270.ts edges270 = true := by decide +kernel
theorem good270 : Good row270.ts := close _ _ valid270 orbit270 (And.intro good361 (And.intro good361 (And.intro good399 (And.intro good361 (And.intro good399 (And.intro good399 (True.intro)))))))
def edges271 : List Edge := [⟨13,⟨1,4,8,2,16,32,64⟩,row362.ts⟩,⟨14,⟨2,4,8,1,32,16,64⟩,row351.ts⟩,⟨22,⟨4,2,1,16,32,8,64⟩,row370.ts⟩,⟨28,⟨8,4,16,32,64,2,1⟩,row397.ts⟩,⟨41,⟨1,2,8,4,32,16,64⟩,row400.ts⟩,⟨70,⟨4,2,32,64,1,8,16⟩,row394.ts⟩]
theorem orbit271 : orbit row271.ts edges271 = true := by decide +kernel
theorem good271 : Good row271.ts := close _ _ valid271 orbit271 (And.intro good362 (And.intro good351 (And.intro good370 (And.intro good397 (And.intro good400 (And.intro good394 (True.intro)))))))
def edges272 : List Edge := [⟨14,⟨2,8,4,1,16,32,64⟩,row360.ts⟩,⟨22,⟨4,2,16,1,32,8,64⟩,row372.ts⟩,⟨28,⟨8,16,2,4,1,64,32⟩,row400.ts⟩,⟨67,⟨2,1,8,64,4,16,32⟩,row385.ts⟩,⟨70,⟨2,4,1,64,32,8,16⟩,row396.ts⟩]
theorem orbit272 : orbit row272.ts edges272 = true := by decide +kernel
theorem good272 : Good row272.ts := close _ _ valid272 orbit272 (And.intro good360 (And.intro good372 (And.intro good400 (And.intro good385 (And.intro good396 (True.intro))))))
def edges273 : List Edge := [⟨22,⟨4,2,16,1,8,32,64⟩,row381.ts⟩,⟨25,⟨8,1,16,2,4,32,64⟩,row381.ts⟩,⟨28,⟨16,4,8,1,2,32,64⟩,row399.ts⟩,⟨35,⟨32,1,2,16,4,8,64⟩,row381.ts⟩,⟨38,⟨2,4,32,1,16,8,64⟩,row399.ts⟩,⟨41,⟨1,8,32,2,16,4,64⟩,row399.ts⟩]
theorem orbit273 : orbit row273.ts edges273 = true := by decide +kernel
theorem good273 : Good row273.ts := close _ _ valid273 orbit273 (And.intro good381 (And.intro good381 (And.intro good399 (And.intro good381 (And.intro good399 (And.intro good399 (True.intro)))))))
def edges274 : List Edge := [⟨67,⟨1,2,4,64,8,16,32⟩,row388.ts⟩,⟨69,⟨1,4,2,64,16,8,32⟩,row388.ts⟩,⟨70,⟨2,4,1,64,32,8,16⟩,row388.ts⟩]
theorem orbit274 : orbit row274.ts edges274 = true := by decide +kernel
theorem good274 : Good row274.ts := close _ _ valid274 orbit274 (And.intro good388 (And.intro good388 (And.intro good388 (True.intro))))
def edges275 : List Edge := [⟨19,⟨1,2,16,4,8,64,32⟩,row369.ts⟩,⟨25,⟨1,8,16,2,32,4,64⟩,row387.ts⟩,⟨35,⟨1,2,32,8,4,64,16⟩,row369.ts⟩,⟨37,⟨1,4,32,2,16,8,64⟩,row387.ts⟩,⟨49,⟨1,16,32,64,4,8,2⟩,row369.ts⟩,⟨67,⟨1,64,2,16,32,4,8⟩,row387.ts⟩]
theorem orbit275 : orbit row275.ts edges275 = true := by decide +kernel
theorem good275 : Good row275.ts := close _ _ valid275 orbit275 (And.intro good369 (And.intro good387 (And.intro good369 (And.intro good387 (And.intro good369 (And.intro good387 (True.intro)))))))
def edges603 : List Edge := []
theorem orbit603 : orbit row603.ts edges603 = true := by decide +kernel
theorem good603 : Good row603.ts := close _ _ valid603 orbit603 (True.intro)
def edges74 : List Edge := [⟨22,⟨1,2,4,8,16,32,64⟩,row157.ts⟩,⟨25,⟨1,2,4,8,16,32,64⟩,row158.ts⟩,⟨26,⟨1,2,4,8,16,32,64⟩,row159.ts⟩,⟨28,⟨1,4,2,8,16,32,64⟩,row159.ts⟩,⟨35,⟨1,2,4,8,16,32,64⟩,row160.ts⟩,⟨37,⟨1,4,2,8,16,32,64⟩,row160.ts⟩,⟨38,⟨1,2,4,8,16,32,64⟩,row161.ts⟩,⟨41,⟨1,2,4,8,16,32,64⟩,row162.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row160.ts⟩,⟨69,⟨1,4,2,8,16,64,32⟩,row160.ts⟩,⟨70,⟨1,2,4,8,16,64,32⟩,row161.ts⟩,⟨73,⟨1,2,4,8,16,64,32⟩,row162.ts⟩]
theorem orbit74 : orbit row74.ts edges74 = true := by decide +kernel
theorem good74 : Good row74.ts := close _ _ valid74 orbit74 (And.intro good157 (And.intro good158 (And.intro good159 (And.intro good159 (And.intro good160 (And.intro good160 (And.intro good161 (And.intro good162 (And.intro good160 (And.intro good160 (And.intro good161 (And.intro good162 (True.intro)))))))))))))
def edges75 : List Edge := [⟨21,⟨1,4,2,8,16,32,64⟩,row159.ts⟩,⟨22,⟨2,4,1,8,16,32,64⟩,row159.ts⟩,⟨25,⟨1,8,2,4,16,32,64⟩,row159.ts⟩,⟨26,⟨2,8,1,4,16,32,64⟩,row159.ts⟩,⟨37,⟨1,2,4,8,16,32,64⟩,row163.ts⟩,⟨38,⟨2,1,4,8,16,32,64⟩,row163.ts⟩,⟨41,⟨1,2,8,4,16,32,64⟩,row163.ts⟩,⟨42,⟨2,1,8,4,16,32,64⟩,row163.ts⟩,⟨69,⟨1,2,4,8,16,64,32⟩,row163.ts⟩,⟨70,⟨2,1,4,8,16,64,32⟩,row163.ts⟩,⟨73,⟨1,2,8,4,16,64,32⟩,row163.ts⟩,⟨74,⟨2,1,8,4,16,64,32⟩,row163.ts⟩]
theorem orbit75 : orbit row75.ts edges75 = true := by decide +kernel
theorem good75 : Good row75.ts := close _ _ valid75 orbit75 (And.intro good159 (And.intro good159 (And.intro good159 (And.intro good159 (And.intro good163 (And.intro good163 (And.intro good163 (And.intro good163 (And.intro good163 (And.intro good163 (And.intro good163 (And.intro good163 (True.intro)))))))))))))
def edges76 : List Edge := [⟨21,⟨1,2,4,8,16,32,64⟩,row160.ts⟩,⟨22,⟨2,1,4,8,16,32,64⟩,row160.ts⟩,⟨25,⟨1,2,8,4,16,32,64⟩,row160.ts⟩,⟨26,⟨2,1,8,4,16,32,64⟩,row160.ts⟩,⟨37,⟨1,2,4,8,32,16,64⟩,row160.ts⟩,⟨38,⟨2,1,4,8,32,16,64⟩,row160.ts⟩,⟨41,⟨1,2,8,4,32,16,64⟩,row160.ts⟩,⟨42,⟨2,1,8,4,32,16,64⟩,row160.ts⟩,⟨67,⟨1,2,4,8,16,32,64⟩,row164.ts⟩,⟨69,⟨1,2,4,8,16,32,64⟩,row165.ts⟩,⟨70,⟨2,1,4,8,16,32,64⟩,row165.ts⟩,⟨73,⟨1,2,8,4,16,32,64⟩,row165.ts⟩,⟨74,⟨2,1,8,4,16,32,64⟩,row165.ts⟩]
theorem orbit76 : orbit row76.ts edges76 = true := by decide +kernel
theorem good76 : Good row76.ts := close _ _ valid76 orbit76 (And.intro good160 (And.intro good160 (And.intro good160 (And.intro good160 (And.intro good160 (And.intro good160 (And.intro good160 (And.intro good160 (And.intro good164 (And.intro good165 (And.intro good165 (And.intro good165 (And.intro good165 (True.intro))))))))))))))
def edges77 : List Edge := [⟨21,⟨1,4,2,8,16,32,64⟩,row160.ts⟩,⟨22,⟨2,1,4,8,16,32,64⟩,row161.ts⟩,⟨25,⟨1,2,8,4,16,32,64⟩,row162.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row163.ts⟩,⟨35,⟨1,2,4,8,32,16,64⟩,row160.ts⟩,⟨38,⟨4,1,2,8,32,16,64⟩,row161.ts⟩,⟨41,⟨1,4,8,2,32,16,64⟩,row162.ts⟩,⟨42,⟨1,4,2,8,32,16,64⟩,row163.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row165.ts⟩,⟨69,⟨1,4,2,8,32,64,16⟩,row165.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row166.ts⟩,⟨73,⟨1,2,4,8,16,32,64⟩,row167.ts⟩]
theorem orbit77 : orbit row77.ts edges77 = true := by decide +kernel
theorem good77 : Good row77.ts := close _ _ valid77 orbit77 (And.intro good160 (And.intro good161 (And.intro good162 (And.intro good163 (And.intro good160 (And.intro good161 (And.intro good162 (And.intro good163 (And.intro good165 (And.intro good165 (And.intro good166 (And.intro good167 (True.intro)))))))))))))
def edges78 : List Edge := [⟨14,⟨1,2,4,8,16,32,64⟩,row158.ts⟩,⟨22,⟨1,2,4,16,8,32,64⟩,row158.ts⟩,⟨26,⟨1,2,8,16,4,32,64⟩,row158.ts⟩,⟨28,⟨1,4,8,16,2,32,64⟩,row158.ts⟩,⟨35,⟨1,2,4,8,16,32,64⟩,row168.ts⟩,⟨37,⟨1,4,2,8,16,32,64⟩,row168.ts⟩,⟨41,⟨1,8,2,4,16,32,64⟩,row168.ts⟩,⟨49,⟨1,16,2,4,8,32,64⟩,row168.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row168.ts⟩,⟨69,⟨1,4,2,8,16,64,32⟩,row168.ts⟩,⟨73,⟨1,8,2,4,16,64,32⟩,row168.ts⟩,⟨81,⟨1,16,2,4,8,64,32⟩,row168.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row169.ts⟩]
theorem orbit78 : orbit row78.ts edges78 = true := by decide +kernel
theorem good78 : Good row78.ts := close _ _ valid78 orbit78 (And.intro good158 (And.intro good158 (And.intro good158 (And.intro good158 (And.intro good168 (And.intro good168 (And.intro good168 (And.intro good168 (And.intro good168 (And.intro good168 (And.intro good168 (And.intro good168 (And.intro good169 (True.intro))))))))))))))
def edges79 : List Edge := [⟨14,⟨1,2,4,8,16,32,64⟩,row159.ts⟩,⟨22,⟨1,2,4,16,8,32,64⟩,row159.ts⟩,⟨25,⟨1,2,8,16,4,32,64⟩,row158.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row170.ts⟩,⟨35,⟨1,2,4,8,16,32,64⟩,row171.ts⟩,⟨38,⟨1,2,4,8,16,32,64⟩,row172.ts⟩,⟨41,⟨1,2,4,8,16,32,64⟩,row173.ts⟩,⟨49,⟨1,2,4,16,8,32,64⟩,row173.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row171.ts⟩,⟨70,⟨1,2,4,8,16,64,32⟩,row172.ts⟩,⟨73,⟨1,2,4,8,16,64,32⟩,row173.ts⟩,⟨81,⟨1,2,4,16,8,64,32⟩,row173.ts⟩]
theorem orbit79 : orbit row79.ts edges79 = true := by decide +kernel
theorem good79 : Good row79.ts := close _ _ valid79 orbit79 (And.intro good159 (And.intro good159 (And.intro good158 (And.intro good170 (And.intro good171 (And.intro good172 (And.intro good173 (And.intro good173 (And.intro good171 (And.intro good172 (And.intro good173 (And.intro good173 (True.intro)))))))))))))
def edges80 : List Edge := [⟨14,⟨1,2,4,8,16,32,64⟩,row160.ts⟩,⟨22,⟨1,2,4,16,8,32,64⟩,row160.ts⟩,⟨25,⟨1,2,4,8,16,32,64⟩,row168.ts⟩,⟨26,⟨1,2,4,8,16,32,64⟩,row171.ts⟩,⟨37,⟨1,2,4,8,16,32,64⟩,row174.ts⟩,⟨38,⟨1,2,4,8,16,32,64⟩,row175.ts⟩,⟨41,⟨1,2,4,8,16,32,64⟩,row176.ts⟩,⟨49,⟨1,2,4,16,8,32,64⟩,row176.ts⟩,⟨67,⟨1,2,4,8,16,32,64⟩,row177.ts⟩,⟨69,⟨1,2,4,8,16,32,64⟩,row178.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row179.ts⟩,⟨73,⟨1,2,4,8,16,32,64⟩,row180.ts⟩,⟨81,⟨1,2,4,16,8,32,64⟩,row180.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row181.ts⟩]
theorem orbit80 : orbit row80.ts edges80 = true := by decide +kernel
theorem good80 : Good row80.ts := close _ _ valid80 orbit80 (And.intro good160 (And.intro good160 (And.intro good168 (And.intro good171 (And.intro good174 (And.intro good175 (And.intro good176 (And.intro good176 (And.intro good177 (And.intro good178 (And.intro good179 (And.intro good180 (And.intro good180 (And.intro good181 (True.intro)))))))))))))))
def edges81 : List Edge := [⟨14,⟨1,2,4,8,16,32,64⟩,row161.ts⟩,⟨22,⟨1,2,4,16,8,32,64⟩,row161.ts⟩,⟨26,⟨1,2,4,8,16,32,64⟩,row172.ts⟩,⟨28,⟨1,4,2,8,16,32,64⟩,row172.ts⟩,⟨35,⟨1,2,4,8,16,32,64⟩,row175.ts⟩,⟨37,⟨1,4,2,8,16,32,64⟩,row175.ts⟩,⟨41,⟨1,2,4,8,16,32,64⟩,row182.ts⟩,⟨49,⟨1,2,4,16,8,32,64⟩,row182.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row179.ts⟩,⟨69,⟨1,4,2,8,16,64,32⟩,row179.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row183.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row184.ts⟩]
theorem orbit81 : orbit row81.ts edges81 = true := by decide +kernel
theorem good81 : Good row81.ts := close _ _ valid81 orbit81 (And.intro good161 (And.intro good161 (And.intro good172 (And.intro good172 (And.intro good175 (And.intro good175 (And.intro good182 (And.intro good182 (And.intro good179 (And.intro good179 (And.intro good183 (And.intro good184 (True.intro)))))))))))))
def edges82 : List Edge := [⟨14,⟨1,2,4,8,16,32,64⟩,row162.ts⟩,⟨25,⟨1,8,2,4,16,32,64⟩,row168.ts⟩,⟨26,⟨1,2,4,8,16,32,64⟩,row173.ts⟩,⟨28,⟨1,4,2,8,16,32,64⟩,row173.ts⟩,⟨35,⟨1,2,4,8,16,32,64⟩,row176.ts⟩,⟨37,⟨1,4,2,8,16,32,64⟩,row176.ts⟩,⟨38,⟨1,2,4,8,16,32,64⟩,row182.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row185.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row180.ts⟩,⟨69,⟨1,4,2,8,16,64,32⟩,row180.ts⟩,⟨73,⟨1,2,4,8,16,32,64⟩,row186.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row187.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row188.ts⟩]
theorem orbit82 : orbit row82.ts edges82 = true := by decide +kernel
theorem good82 : Good row82.ts := close _ _ valid82 orbit82 (And.intro good162 (And.intro good168 (And.intro good173 (And.intro good173 (And.intro good176 (And.intro good176 (And.intro good182 (And.intro good185 (And.intro good180 (And.intro good180 (And.intro good186 (And.intro good187 (And.intro good188 (True.intro))))))))))))))
def edges83 : List Edge := [⟨25,⟨1,2,4,8,16,32,64⟩,row169.ts⟩,⟨35,⟨1,2,4,8,16,32,64⟩,row181.ts⟩,⟨37,⟨1,4,2,8,16,32,64⟩,row181.ts⟩,⟨38,⟨1,2,4,8,16,32,64⟩,row184.ts⟩,⟨41,⟨1,2,4,8,16,32,64⟩,row188.ts⟩,⟨49,⟨1,2,4,16,8,32,64⟩,row188.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row181.ts⟩,⟨69,⟨1,4,2,8,16,64,32⟩,row181.ts⟩,⟨70,⟨1,2,4,8,16,64,32⟩,row184.ts⟩,⟨73,⟨1,2,4,8,16,64,32⟩,row188.ts⟩,⟨81,⟨1,2,4,16,8,64,32⟩,row188.ts⟩]
theorem orbit83 : orbit row83.ts edges83 = true := by decide +kernel
theorem good83 : Good row83.ts := close _ _ valid83 orbit83 (And.intro good169 (And.intro good181 (And.intro good181 (And.intro good184 (And.intro good188 (And.intro good188 (And.intro good181 (And.intro good181 (And.intro good184 (And.intro good188 (And.intro good188 (True.intro))))))))))))
def edges84 : List Edge := [⟨14,⟨2,4,1,8,16,32,64⟩,row159.ts⟩,⟨21,⟨1,4,2,16,8,32,64⟩,row159.ts⟩,⟨25,⟨1,2,8,4,16,32,64⟩,row170.ts⟩,⟨26,⟨2,1,16,4,8,32,64⟩,row170.ts⟩,⟨37,⟨1,2,4,8,16,32,64⟩,row189.ts⟩,⟨38,⟨2,1,4,16,8,32,64⟩,row189.ts⟩,⟨42,⟨1,2,4,8,16,32,64⟩,row190.ts⟩,⟨49,⟨2,1,4,16,8,32,64⟩,row190.ts⟩,⟨69,⟨1,2,4,8,16,64,32⟩,row189.ts⟩,⟨70,⟨2,1,4,16,8,64,32⟩,row189.ts⟩,⟨74,⟨1,2,4,8,16,64,32⟩,row190.ts⟩,⟨81,⟨2,1,4,16,8,64,32⟩,row190.ts⟩]
theorem orbit84 : orbit row84.ts edges84 = true := by decide +kernel
theorem good84 : Good row84.ts := close _ _ valid84 orbit84 (And.intro good159 (And.intro good159 (And.intro good170 (And.intro good170 (And.intro good189 (And.intro good189 (And.intro good190 (And.intro good190 (And.intro good189 (And.intro good189 (And.intro good190 (And.intro good190 (True.intro)))))))))))))
def edges85 : List Edge := [⟨14,⟨2,1,4,8,16,32,64⟩,row160.ts⟩,⟨21,⟨1,2,4,16,8,32,64⟩,row160.ts⟩,⟨25,⟨1,2,8,4,16,32,64⟩,row171.ts⟩,⟨26,⟨2,1,16,4,8,32,64⟩,row171.ts⟩,⟨37,⟨1,2,4,8,32,16,64⟩,row175.ts⟩,⟨38,⟨2,1,4,16,32,8,64⟩,row175.ts⟩,⟨42,⟨1,2,4,8,16,32,64⟩,row191.ts⟩,⟨49,⟨2,1,4,16,8,32,64⟩,row191.ts⟩,⟨67,⟨1,2,4,8,16,32,64⟩,row192.ts⟩,⟨69,⟨1,2,4,8,16,32,64⟩,row193.ts⟩,⟨70,⟨2,1,4,16,8,32,64⟩,row193.ts⟩,⟨74,⟨1,2,4,8,16,32,64⟩,row194.ts⟩,⟨81,⟨2,1,4,16,8,32,64⟩,row194.ts⟩]
theorem orbit85 : orbit row85.ts edges85 = true := by decide +kernel
theorem good85 : Good row85.ts := close _ _ valid85 orbit85 (And.intro good160 (And.intro good160 (And.intro good171 (And.intro good171 (And.intro good175 (And.intro good175 (And.intro good191 (And.intro good191 (And.intro good192 (And.intro good193 (And.intro good193 (And.intro good194 (And.intro good194 (True.intro))))))))))))))
def edges86 : List Edge := [⟨14,⟨2,1,4,8,16,32,64⟩,row161.ts⟩,⟨21,⟨1,4,2,16,8,32,64⟩,row160.ts⟩,⟨25,⟨1,2,8,4,16,32,64⟩,row173.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row189.ts⟩,⟨35,⟨1,2,4,8,32,16,64⟩,row175.ts⟩,⟨38,⟨1,2,4,8,16,32,64⟩,row195.ts⟩,⟨42,⟨1,2,4,8,16,32,64⟩,row196.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row197.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row193.ts⟩,⟨69,⟨1,2,4,8,16,32,64⟩,row198.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row199.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row200.ts⟩]
theorem orbit86 : orbit row86.ts edges86 = true := by decide +kernel
theorem good86 : Good row86.ts := close _ _ valid86 orbit86 (And.intro good161 (And.intro good160 (And.intro good173 (And.intro good189 (And.intro good175 (And.intro good195 (And.intro good196 (And.intro good197 (And.intro good193 (And.intro good198 (And.intro good199 (And.intro good200 (True.intro)))))))))))))
def edges87 : List Edge := [⟨14,⟨2,1,4,8,16,32,64⟩,row162.ts⟩,⟨25,⟨1,2,8,4,16,32,64⟩,row172.ts⟩,⟨26,⟨2,1,16,8,4,32,64⟩,row173.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row190.ts⟩,⟨35,⟨1,2,4,8,16,32,64⟩,row191.ts⟩,⟨37,⟨1,2,4,8,16,32,64⟩,row196.ts⟩,⟨38,⟨2,1,4,16,8,32,64⟩,row197.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row201.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row194.ts⟩,⟨70,⟨2,1,4,16,8,64,32⟩,row200.ts⟩,⟨74,⟨1,2,4,8,16,32,64⟩,row202.ts⟩]
theorem orbit87 : orbit row87.ts edges87 = true := by decide +kernel
theorem good87 : Good row87.ts := close _ _ valid87 orbit87 (And.intro good162 (And.intro good172 (And.intro good173 (And.intro good190 (And.intro good191 (And.intro good196 (And.intro good197 (And.intro good201 (And.intro good194 (And.intro good200 (And.intro good202 (True.intro))))))))))))
def edges88 : List Edge := [⟨14,⟨1,2,4,8,16,32,64⟩,row163.ts⟩,⟨21,⟨1,4,2,8,16,32,64⟩,row171.ts⟩,⟨22,⟨1,2,4,8,16,32,64⟩,row189.ts⟩,⟨25,⟨1,8,2,4,16,32,64⟩,row173.ts⟩,⟨38,⟨1,4,2,8,32,16,64⟩,row196.ts⟩,⟨41,⟨1,4,8,2,32,16,64⟩,row182.ts⟩,⟨42,⟨1,2,4,8,16,32,64⟩,row203.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row204.ts⟩,⟨69,⟨1,2,4,8,16,32,64⟩,row205.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row206.ts⟩,⟨73,⟨1,2,4,8,16,32,64⟩,row207.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row208.ts⟩]
theorem orbit88 : orbit row88.ts edges88 = true := by decide +kernel
theorem good88 : Good row88.ts := close _ _ valid88 orbit88 (And.intro good163 (And.intro good171 (And.intro good189 (And.intro good173 (And.intro good196 (And.intro good182 (And.intro good203 (And.intro good204 (And.intro good205 (And.intro good206 (And.intro good207 (And.intro good208 (True.intro)))))))))))))
def edges89 : List Edge := [⟨14,⟨2,1,4,8,16,32,64⟩,row163.ts⟩,⟨21,⟨1,4,2,8,16,32,64⟩,row172.ts⟩,⟨22,⟨2,1,4,16,8,32,64⟩,row189.ts⟩,⟨26,⟨1,2,8,4,16,32,64⟩,row190.ts⟩,⟨37,⟨1,4,2,8,32,16,64⟩,row196.ts⟩,⟨41,⟨1,2,8,4,16,32,64⟩,row203.ts⟩,⟨42,⟨1,2,4,8,16,32,64⟩,row209.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row210.ts⟩,⟨69,⟨1,2,4,8,16,64,32⟩,row206.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row211.ts⟩,⟨74,⟨1,2,4,8,16,32,64⟩,row212.ts⟩]
theorem orbit89 : orbit row89.ts edges89 = true := by decide +kernel
theorem good89 : Good row89.ts := close _ _ valid89 orbit89 (And.intro good163 (And.intro good172 (And.intro good189 (And.intro good190 (And.intro good196 (And.intro good203 (And.intro good209 (And.intro good210 (And.intro good206 (And.intro good211 (And.intro good212 (True.intro))))))))))))
def edges90 : List Edge := [⟨21,⟨1,4,2,16,8,32,64⟩,row173.ts⟩,⟨22,⟨2,1,4,16,8,32,64⟩,row190.ts⟩,⟨25,⟨1,8,2,16,4,32,64⟩,row173.ts⟩,⟨26,⟨2,1,8,16,4,32,64⟩,row190.ts⟩,⟨37,⟨1,2,4,8,16,32,64⟩,row204.ts⟩,⟨38,⟨1,2,4,8,16,32,64⟩,row210.ts⟩,⟨41,⟨1,2,8,4,16,32,64⟩,row204.ts⟩,⟨42,⟨1,2,8,4,16,32,64⟩,row210.ts⟩,⟨69,⟨1,2,4,8,16,64,32⟩,row208.ts⟩,⟨73,⟨1,2,8,4,16,64,32⟩,row208.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row213.ts⟩]
theorem orbit90 : orbit row90.ts edges90 = true := by decide +kernel
theorem good90 : Good row90.ts := close _ _ valid90 orbit90 (And.intro good173 (And.intro good190 (And.intro good173 (And.intro good190 (And.intro good204 (And.intro good210 (And.intro good204 (And.intro good210 (And.intro good208 (And.intro good208 (And.intro good213 (True.intro))))))))))))
def edges91 : List Edge := [⟨21,⟨1,2,4,16,8,32,64⟩,row176.ts⟩,⟨22,⟨2,1,4,16,8,32,64⟩,row191.ts⟩,⟨25,⟨1,2,8,16,4,32,64⟩,row176.ts⟩,⟨26,⟨2,1,8,16,4,32,64⟩,row191.ts⟩,⟨37,⟨1,2,4,32,8,16,64⟩,row176.ts⟩,⟨38,⟨2,1,4,32,8,16,64⟩,row191.ts⟩,⟨41,⟨1,2,8,32,4,16,64⟩,row176.ts⟩,⟨42,⟨2,1,8,32,4,16,64⟩,row191.ts⟩,⟨67,⟨1,2,4,8,16,32,64⟩,row214.ts⟩,⟨69,⟨1,2,4,8,16,32,64⟩,row215.ts⟩,⟨73,⟨1,2,8,4,16,32,64⟩,row215.ts⟩,⟨81,⟨1,2,16,32,4,8,64⟩,row215.ts⟩,⟨97,⟨1,2,32,16,4,8,64⟩,row215.ts⟩]
theorem orbit91 : orbit row91.ts edges91 = true := by decide +kernel
theorem good91 : Good row91.ts := close _ _ valid91 orbit91 (And.intro good176 (And.intro good191 (And.intro good176 (And.intro good191 (And.intro good176 (And.intro good191 (And.intro good176 (And.intro good191 (And.intro good214 (And.intro good215 (And.intro good215 (And.intro good215 (And.intro good215 (True.intro))))))))))))))
def edges92 : List Edge := [⟨14,⟨1,2,4,8,16,32,64⟩,row164.ts⟩,⟨21,⟨1,2,4,8,16,32,64⟩,row177.ts⟩,⟨22,⟨1,2,4,8,16,32,64⟩,row192.ts⟩,⟨25,⟨1,2,8,4,16,32,64⟩,row177.ts⟩,⟨26,⟨1,2,8,4,16,32,64⟩,row192.ts⟩,⟨37,⟨1,2,4,8,32,16,64⟩,row177.ts⟩,⟨38,⟨1,2,4,8,32,16,64⟩,row192.ts⟩,⟨41,⟨1,2,8,4,32,16,64⟩,row177.ts⟩,⟨42,⟨1,2,8,4,32,16,64⟩,row192.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row214.ts⟩,⟨69,⟨1,2,4,8,64,16,32⟩,row177.ts⟩,⟨70,⟨1,2,4,8,64,16,32⟩,row192.ts⟩,⟨73,⟨1,2,8,4,64,16,32⟩,row177.ts⟩,⟨74,⟨1,2,8,4,64,16,32⟩,row192.ts⟩,⟨81,⟨1,2,4,8,16,64,32⟩,row214.ts⟩,⟨97,⟨1,2,4,8,32,64,16⟩,row214.ts⟩]
theorem orbit92 : orbit row92.ts edges92 = true := by decide +kernel
theorem good92 : Good row92.ts := close _ _ valid92 orbit92 (And.intro good164 (And.intro good177 (And.intro good192 (And.intro good177 (And.intro good192 (And.intro good177 (And.intro good192 (And.intro good177 (And.intro good192 (And.intro good214 (And.intro good177 (And.intro good192 (And.intro good177 (And.intro good192 (And.intro good214 (And.intro good214 (True.intro)))))))))))))))))
def edges93 : List Edge := [⟨14,⟨1,2,4,8,16,32,64⟩,row165.ts⟩,⟨21,⟨1,2,4,8,16,32,64⟩,row178.ts⟩,⟨22,⟨1,2,4,8,16,32,64⟩,row193.ts⟩,⟨25,⟨1,2,8,4,16,32,64⟩,row180.ts⟩,⟨37,⟨1,2,4,8,32,16,64⟩,row178.ts⟩,⟨38,⟨1,2,4,8,32,16,64⟩,row193.ts⟩,⟨41,⟨1,2,8,4,32,16,64⟩,row180.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row215.ts⟩,⟨67,⟨1,2,4,8,64,16,32⟩,row177.ts⟩,⟨70,⟨1,4,2,8,64,16,32⟩,row198.ts⟩,⟨73,⟨1,4,8,2,64,16,32⟩,row186.ts⟩,⟨74,⟨1,4,2,8,64,16,32⟩,row205.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row216.ts⟩,⟨97,⟨1,2,4,8,32,16,64⟩,row216.ts⟩]
theorem orbit93 : orbit row93.ts edges93 = true := by decide +kernel
theorem good93 : Good row93.ts := close _ _ valid93 orbit93 (And.intro good165 (And.intro good178 (And.intro good193 (And.intro good180 (And.intro good178 (And.intro good193 (And.intro good180 (And.intro good215 (And.intro good177 (And.intro good198 (And.intro good186 (And.intro good205 (And.intro good216 (And.intro good216 (True.intro)))))))))))))))
def edges94 : List Edge := [⟨14,⟨2,1,4,8,16,32,64⟩,row165.ts⟩,⟨21,⟨1,2,4,8,16,32,64⟩,row179.ts⟩,⟨22,⟨2,1,4,16,8,32,64⟩,row193.ts⟩,⟨26,⟨1,2,8,4,16,32,64⟩,row194.ts⟩,⟨37,⟨1,2,4,8,32,16,64⟩,row179.ts⟩,⟨38,⟨2,1,4,32,8,16,64⟩,row193.ts⟩,⟨42,⟨1,2,8,4,32,16,64⟩,row194.ts⟩,⟨67,⟨1,2,4,8,64,16,32⟩,row192.ts⟩,⟨69,⟨1,4,2,8,64,16,32⟩,row198.ts⟩,⟨73,⟨1,8,2,4,64,16,32⟩,row205.ts⟩,⟨74,⟨1,2,4,8,16,32,64⟩,row217.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row218.ts⟩,⟨97,⟨1,2,4,8,32,16,64⟩,row218.ts⟩]
theorem orbit94 : orbit row94.ts edges94 = true := by decide +kernel
theorem good94 : Good row94.ts := close _ _ valid94 orbit94 (And.intro good165 (And.intro good179 (And.intro good193 (And.intro good194 (And.intro good179 (And.intro good193 (And.intro good194 (And.intro good192 (And.intro good198 (And.intro good205 (And.intro good217 (And.intro good218 (And.intro good218 (True.intro))))))))))))))
def edges95 : List Edge := [⟨21,⟨1,2,4,16,8,32,64⟩,row180.ts⟩,⟨22,⟨2,1,4,16,8,32,64⟩,row194.ts⟩,⟨25,⟨1,2,8,16,4,32,64⟩,row180.ts⟩,⟨26,⟨2,1,8,16,4,32,64⟩,row194.ts⟩,⟨37,⟨1,2,4,8,32,16,64⟩,row181.ts⟩,⟨41,⟨1,2,8,4,32,16,64⟩,row181.ts⟩,⟨49,⟨1,2,16,32,4,8,64⟩,row215.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row214.ts⟩,⟨69,⟨1,2,4,8,16,32,64⟩,row216.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row218.ts⟩,⟨73,⟨1,2,8,4,16,32,64⟩,row216.ts⟩,⟨74,⟨1,2,8,4,16,32,64⟩,row218.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row219.ts⟩]
theorem orbit95 : orbit row95.ts edges95 = true := by decide +kernel
theorem good95 : Good row95.ts := close _ _ valid95 orbit95 (And.intro good180 (And.intro good194 (And.intro good180 (And.intro good194 (And.intro good181 (And.intro good181 (And.intro good215 (And.intro good214 (And.intro good216 (And.intro good218 (And.intro good216 (And.intro good218 (And.intro good219 (True.intro))))))))))))))
def edges96 : List Edge := [⟨21,⟨1,4,2,16,8,32,64⟩,row176.ts⟩,⟨22,⟨1,2,4,8,16,32,64⟩,row197.ts⟩,⟨25,⟨1,2,8,4,16,32,64⟩,row185.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row204.ts⟩,⟨35,⟨1,2,4,32,8,16,64⟩,row176.ts⟩,⟨38,⟨1,4,2,8,32,16,64⟩,row197.ts⟩,⟨41,⟨1,4,8,2,32,16,64⟩,row185.ts⟩,⟨42,⟨1,4,2,8,32,16,64⟩,row204.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row216.ts⟩,⟨69,⟨1,4,2,8,32,64,16⟩,row216.ts⟩,⟨73,⟨1,2,4,8,16,32,64⟩,row220.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row221.ts⟩,⟨97,⟨1,4,2,8,32,16,64⟩,row221.ts⟩]
theorem orbit96 : orbit row96.ts edges96 = true := by decide +kernel
theorem good96 : Good row96.ts := close _ _ valid96 orbit96 (And.intro good176 (And.intro good197 (And.intro good185 (And.intro good204 (And.intro good176 (And.intro good197 (And.intro good185 (And.intro good204 (And.intro good216 (And.intro good216 (And.intro good220 (And.intro good221 (And.intro good221 (True.intro))))))))))))))
def edges97 : List Edge := [⟨14,⟨1,2,4,8,16,32,64⟩,row166.ts⟩,⟨21,⟨1,4,2,8,16,32,64⟩,row179.ts⟩,⟨22,⟨1,2,4,8,16,32,64⟩,row199.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row206.ts⟩,⟨35,⟨1,2,4,8,32,16,64⟩,row179.ts⟩,⟨38,⟨1,4,2,8,32,16,64⟩,row199.ts⟩,⟨42,⟨1,4,2,8,32,16,64⟩,row206.ts⟩,⟨67,⟨1,2,4,8,64,16,32⟩,row193.ts⟩,⟨69,⟨1,4,2,8,64,32,16⟩,row193.ts⟩,⟨73,⟨1,8,2,4,64,16,32⟩,row207.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row222.ts⟩,⟨97,⟨1,4,2,8,32,16,64⟩,row222.ts⟩]
theorem orbit97 : orbit row97.ts edges97 = true := by decide +kernel
theorem good97 : Good row97.ts := close _ _ valid97 orbit97 (And.intro good166 (And.intro good179 (And.intro good199 (And.intro good206 (And.intro good179 (And.intro good199 (And.intro good206 (And.intro good193 (And.intro good193 (And.intro good207 (And.intro good222 (And.intro good222 (True.intro)))))))))))))
def edges98 : List Edge := [⟨14,⟨1,2,4,8,16,32,64⟩,row167.ts⟩,⟨21,⟨1,4,2,8,16,32,64⟩,row180.ts⟩,⟨25,⟨1,8,2,4,16,64,32⟩,row180.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row207.ts⟩,⟨35,⟨1,2,4,8,32,16,64⟩,row180.ts⟩,⟨41,⟨1,8,4,2,32,64,16⟩,row180.ts⟩,⟨42,⟨1,4,2,8,32,16,64⟩,row207.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row220.ts⟩,⟨67,⟨1,2,8,4,64,16,32⟩,row180.ts⟩,⟨69,⟨1,4,8,2,64,32,16⟩,row180.ts⟩,⟨70,⟨1,8,2,4,64,16,32⟩,row207.ts⟩,⟨81,⟨1,2,8,4,16,64,32⟩,row220.ts⟩,⟨97,⟨1,4,8,2,32,64,16⟩,row220.ts⟩]
theorem orbit98 : orbit row98.ts edges98 = true := by decide +kernel
theorem good98 : Good row98.ts := close _ _ valid98 orbit98 (And.intro good167 (And.intro good180 (And.intro good180 (And.intro good207 (And.intro good180 (And.intro good180 (And.intro good207 (And.intro good220 (And.intro good180 (And.intro good180 (And.intro good207 (And.intro good220 (And.intro good220 (True.intro))))))))))))))
def edges99 : List Edge := [⟨21,⟨1,4,2,16,8,32,64⟩,row180.ts⟩,⟨22,⟨1,2,4,8,16,32,64⟩,row200.ts⟩,⟨25,⟨1,2,8,4,16,32,64⟩,row187.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row208.ts⟩,⟨35,⟨1,2,4,8,32,16,64⟩,row181.ts⟩,⟨41,⟨1,4,8,2,32,16,64⟩,row188.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row221.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row215.ts⟩,⟨69,⟨1,4,2,8,64,32,16⟩,row216.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row222.ts⟩,⟨73,⟨1,2,8,4,16,64,32⟩,row220.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row223.ts⟩]
theorem orbit99 : orbit row99.ts edges99 = true := by decide +kernel
theorem good99 : Good row99.ts := close _ _ valid99 orbit99 (And.intro good180 (And.intro good200 (And.intro good187 (And.intro good208 (And.intro good181 (And.intro good188 (And.intro good221 (And.intro good215 (And.intro good216 (And.intro good222 (And.intro good220 (And.intro good223 (True.intro)))))))))))))
def edges100 : List Edge := [⟨14,⟨2,4,8,1,32,16,64⟩,row162.ts⟩,⟨22,⟨2,1,4,16,8,32,64⟩,row197.ts⟩,⟨26,⟨2,1,8,16,4,32,64⟩,row197.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row209.ts⟩,⟨35,⟨2,1,32,4,8,16,64⟩,row171.ts⟩,⟨37,⟨1,4,2,8,32,16,64⟩,row189.ts⟩,⟨41,⟨1,8,2,4,32,16,64⟩,row189.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row224.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row217.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row225.ts⟩,⟨74,⟨1,2,8,4,16,32,64⟩,row225.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row226.ts⟩]
theorem orbit100 : orbit row100.ts edges100 = true := by decide +kernel
theorem good100 : Good row100.ts := close _ _ valid100 orbit100 (And.intro good162 (And.intro good197 (And.intro good197 (And.intro good209 (And.intro good171 (And.intro good189 (And.intro good189 (And.intro good224 (And.intro good217 (And.intro good225 (And.intro good225 (And.intro good226 (True.intro)))))))))))))
def edges101 : List Edge := [⟨21,⟨1,2,4,16,8,32,64⟩,row182.ts⟩,⟨22,⟨2,1,4,16,8,32,64⟩,row196.ts⟩,⟨26,⟨1,2,8,4,16,32,64⟩,row201.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row210.ts⟩,⟨35,⟨2,1,4,32,8,16,64⟩,row191.ts⟩,⟨37,⟨1,4,2,8,32,16,64⟩,row197.ts⟩,⟨41,⟨1,8,2,4,32,16,64⟩,row204.ts⟩,⟨42,⟨1,2,4,8,16,32,64⟩,row224.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row218.ts⟩,⟨69,⟨1,2,4,8,16,64,32⟩,row222.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row227.ts⟩]
theorem orbit101 : orbit row101.ts edges101 = true := by decide +kernel
theorem good101 : Good row101.ts := close _ _ valid101 orbit101 (And.intro good182 (And.intro good196 (And.intro good201 (And.intro good210 (And.intro good191 (And.intro good197 (And.intro good204 (And.intro good224 (And.intro good218 (And.intro good222 (And.intro good227 (True.intro))))))))))))
def edges102 : List Edge := [⟨14,⟨2,4,1,8,32,64,16⟩,row165.ts⟩,⟨21,⟨1,2,4,8,16,32,64⟩,row183.ts⟩,⟨22,⟨2,1,4,16,8,32,64⟩,row198.ts⟩,⟨26,⟨1,2,8,4,16,32,64⟩,row202.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row211.ts⟩,⟨35,⟨2,1,4,32,8,16,64⟩,row193.ts⟩,⟨37,⟨1,4,2,8,32,16,64⟩,row199.ts⟩,⟨42,⟨1,2,4,8,16,32,64⟩,row225.ts⟩,⟨67,⟨2,1,4,64,8,16,32⟩,row193.ts⟩,⟨69,⟨1,4,2,8,64,16,32⟩,row199.ts⟩,⟨74,⟨1,2,4,8,16,64,32⟩,row225.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row228.ts⟩]
theorem orbit102 : orbit row102.ts edges102 = true := by decide +kernel
theorem good102 : Good row102.ts := close _ _ valid102 orbit102 (And.intro good165 (And.intro good183 (And.intro good198 (And.intro good202 (And.intro good211 (And.intro good193 (And.intro good199 (And.intro good225 (And.intro good193 (And.intro good199 (And.intro good225 (And.intro good228 (True.intro)))))))))))))
def edges103 : List Edge := [⟨14,⟨2,1,4,8,16,32,64⟩,row167.ts⟩,⟨22,⟨2,1,4,16,8,32,64⟩,row200.ts⟩,⟨26,⟨2,1,8,16,4,64,32⟩,row200.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row212.ts⟩,⟨35,⟨1,2,4,8,32,16,64⟩,row194.ts⟩,⟨41,⟨1,8,2,4,32,16,64⟩,row206.ts⟩,⟨42,⟨1,2,8,4,16,32,64⟩,row225.ts⟩,⟨67,⟨1,2,8,4,64,16,32⟩,row194.ts⟩,⟨69,⟨1,4,2,8,64,16,32⟩,row206.ts⟩,⟨70,⟨1,2,4,8,16,64,32⟩,row225.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row229.ts⟩]
theorem orbit103 : orbit row103.ts edges103 = true := by decide +kernel
theorem good103 : Good row103.ts := close _ _ valid103 orbit103 (And.intro good167 (And.intro good200 (And.intro good200 (And.intro good212 (And.intro good194 (And.intro good206 (And.intro good225 (And.intro good194 (And.intro good206 (And.intro good225 (And.intro good229 (True.intro))))))))))))
def edges104 : List Edge := [⟨21,⟨1,2,4,8,16,32,64⟩,row184.ts⟩,⟨35,⟨2,1,4,32,8,16,64⟩,row194.ts⟩,⟨37,⟨1,4,2,8,32,16,64⟩,row200.ts⟩,⟨41,⟨1,8,2,4,32,16,64⟩,row208.ts⟩,⟨42,⟨1,2,4,8,16,32,64⟩,row226.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row227.ts⟩,⟨67,⟨1,2,4,8,64,16,32⟩,row218.ts⟩,⟨69,⟨1,4,2,8,64,16,32⟩,row222.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row228.ts⟩,⟨74,⟨1,2,4,8,16,32,64⟩,row229.ts⟩]
theorem orbit104 : orbit row104.ts edges104 = true := by decide +kernel
theorem good104 : Good row104.ts := close _ _ valid104 orbit104 (And.intro good184 (And.intro good194 (And.intro good200 (And.intro good208 (And.intro good226 (And.intro good227 (And.intro good218 (And.intro good222 (And.intro good228 (And.intro good229 (True.intro)))))))))))
def edges105 : List Edge := [⟨21,⟨1,2,4,16,8,32,64⟩,row186.ts⟩,⟨22,⟨2,1,4,16,8,32,64⟩,row202.ts⟩,⟨25,⟨1,2,8,16,4,32,64⟩,row186.ts⟩,⟨26,⟨2,1,8,16,4,32,64⟩,row202.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row213.ts⟩,⟨35,⟨1,2,16,32,4,8,64⟩,row215.ts⟩,⟨37,⟨1,2,4,8,16,32,64⟩,row221.ts⟩,⟨41,⟨1,2,8,4,16,32,64⟩,row221.ts⟩,⟨67,⟨1,2,16,64,4,8,32⟩,row215.ts⟩,⟨69,⟨1,2,4,8,16,64,32⟩,row221.ts⟩,⟨73,⟨1,2,8,4,16,64,32⟩,row221.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row230.ts⟩]
theorem orbit105 : orbit row105.ts edges105 = true := by decide +kernel
theorem good105 : Good row105.ts := close _ _ valid105 orbit105 (And.intro good186 (And.intro good202 (And.intro good186 (And.intro good202 (And.intro good213 (And.intro good215 (And.intro good221 (And.intro good221 (And.intro good215 (And.intro good221 (And.intro good221 (And.intro good230 (True.intro)))))))))))))
def edges106 : List Edge := [⟨21,⟨1,2,4,16,8,32,64⟩,row188.ts⟩,⟨25,⟨1,2,8,16,4,32,64⟩,row188.ts⟩,⟨35,⟨1,2,32,16,4,8,64⟩,row215.ts⟩,⟨37,⟨1,4,2,8,32,16,64⟩,row221.ts⟩,⟨38,⟨1,2,4,8,16,32,64⟩,row227.ts⟩,⟨41,⟨1,8,2,4,32,16,64⟩,row221.ts⟩,⟨42,⟨1,2,8,4,16,32,64⟩,row227.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row219.ts⟩,⟨69,⟨1,2,4,8,16,64,32⟩,row223.ts⟩,⟨73,⟨1,2,8,4,16,64,32⟩,row223.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row230.ts⟩]
theorem orbit106 : orbit row106.ts edges106 = true := by decide +kernel
theorem good106 : Good row106.ts := close _ _ valid106 orbit106 (And.intro good188 (And.intro good188 (And.intro good215 (And.intro good221 (And.intro good227 (And.intro good221 (And.intro good227 (And.intro good219 (And.intro good223 (And.intro good223 (And.intro good230 (True.intro))))))))))))
def edges107 : List Edge := [⟨14,⟨2,4,8,1,16,32,64⟩,row157.ts⟩,⟨19,⟨2,1,16,4,8,32,64⟩,row170.ts⟩,⟨21,⟨4,1,16,2,8,32,64⟩,row170.ts⟩,⟨25,⟨8,1,16,2,4,32,64⟩,row170.ts⟩,⟨38,⟨1,2,4,8,16,32,64⟩,row231.ts⟩,⟨42,⟨1,2,8,4,16,32,64⟩,row231.ts⟩,⟨44,⟨1,4,8,2,16,32,64⟩,row231.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row232.ts⟩,⟨70,⟨1,2,4,8,16,64,32⟩,row231.ts⟩,⟨74,⟨1,2,8,4,16,64,32⟩,row231.ts⟩,⟨76,⟨1,4,8,2,16,64,32⟩,row231.ts⟩,⟨81,⟨1,2,4,8,16,64,32⟩,row232.ts⟩]
theorem orbit107 : orbit row107.ts edges107 = true := by decide +kernel
theorem good107 : Good row107.ts := close _ _ valid107 orbit107 (And.intro good157 (And.intro good170 (And.intro good170 (And.intro good170 (And.intro good231 (And.intro good231 (And.intro good231 (And.intro good232 (And.intro good231 (And.intro good231 (And.intro good231 (And.intro good232 (True.intro)))))))))))))
def edges108 : List Edge := [⟨14,⟨2,4,8,1,16,32,64⟩,row160.ts⟩,⟨19,⟨2,1,16,4,8,32,64⟩,row173.ts⟩,⟨21,⟨4,1,2,16,8,32,64⟩,row189.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row231.ts⟩,⟨35,⟨2,1,4,32,8,16,64⟩,row197.ts⟩,⟨42,⟨1,2,4,8,16,32,64⟩,row233.ts⟩,⟨44,⟨1,2,4,8,16,32,64⟩,row234.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row235.ts⟩,⟨67,⟨1,2,4,8,64,16,32⟩,row225.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row236.ts⟩,⟨74,⟨1,2,4,8,16,32,64⟩,row237.ts⟩,⟨76,⟨1,2,4,8,16,32,64⟩,row238.ts⟩]
theorem orbit108 : orbit row108.ts edges108 = true := by decide +kernel
theorem good108 : Good row108.ts := close _ _ valid108 orbit108 (And.intro good160 (And.intro good173 (And.intro good189 (And.intro good231 (And.intro good197 (And.intro good233 (And.intro good234 (And.intro good235 (And.intro good225 (And.intro good236 (And.intro good237 (And.intro good238 (True.intro)))))))))))))
def edges109 : List Edge := [⟨14,⟨2,4,8,1,16,32,64⟩,row161.ts⟩,⟨21,⟨1,4,2,8,16,32,64⟩,row190.ts⟩,⟨25,⟨1,8,2,4,16,32,64⟩,row190.ts⟩,⟨28,⟨1,4,8,2,16,32,64⟩,row231.ts⟩,⟨35,⟨1,2,4,8,32,16,64⟩,row209.ts⟩,⟨38,⟨1,2,4,8,16,32,64⟩,row234.ts⟩,⟨42,⟨1,2,8,4,16,32,64⟩,row234.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row239.ts⟩,⟨70,⟨1,2,4,8,16,64,32⟩,row238.ts⟩,⟨74,⟨1,2,8,4,16,64,32⟩,row238.ts⟩,⟨76,⟨1,2,4,8,16,32,64⟩,row240.ts⟩]
theorem orbit109 : orbit row109.ts edges109 = true := by decide +kernel
theorem good109 : Good row109.ts := close _ _ valid109 orbit109 (And.intro good161 (And.intro good190 (And.intro good190 (And.intro good231 (And.intro good209 (And.intro good234 (And.intro good234 (And.intro good239 (And.intro good238 (And.intro good238 (And.intro good240 (True.intro))))))))))))
def edges110 : List Edge := [⟨19,⟨2,1,16,4,8,32,64⟩,row172.ts⟩,⟨21,⟨4,1,2,16,8,32,64⟩,row190.ts⟩,⟨25,⟨8,1,2,16,4,32,64⟩,row190.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row232.ts⟩,⟨35,⟨1,2,4,8,32,16,64⟩,row224.ts⟩,⟨38,⟨1,2,4,8,16,32,64⟩,row235.ts⟩,⟨42,⟨1,2,8,4,16,32,64⟩,row235.ts⟩,⟨44,⟨1,2,4,8,16,32,64⟩,row239.ts⟩,⟨67,⟨1,2,4,8,64,16,32⟩,row226.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row241.ts⟩]
theorem orbit110 : orbit row110.ts edges110 = true := by decide +kernel
theorem good110 : Good row110.ts := close _ _ valid110 orbit110 (And.intro good172 (And.intro good190 (And.intro good190 (And.intro good232 (And.intro good224 (And.intro good235 (And.intro good235 (And.intro good239 (And.intro good226 (And.intro good241 (True.intro)))))))))))
def edges111 : List Edge := [⟨19,⟨2,1,4,16,8,32,64⟩,row196.ts⟩,⟨21,⟨4,1,2,16,8,32,64⟩,row196.ts⟩,⟨26,⟨1,2,4,8,16,32,64⟩,row235.ts⟩,⟨28,⟨1,4,2,8,16,32,64⟩,row235.ts⟩,⟨35,⟨2,1,4,32,8,16,64⟩,row196.ts⟩,⟨37,⟨4,1,2,32,8,16,64⟩,row196.ts⟩,⟨42,⟨1,2,4,8,32,16,64⟩,row235.ts⟩,⟨44,⟨1,4,2,8,32,16,64⟩,row235.ts⟩,⟨67,⟨1,2,4,8,64,16,32⟩,row228.ts⟩,⟨69,⟨1,4,2,8,64,16,32⟩,row228.ts⟩]
theorem orbit111 : orbit row111.ts edges111 = true := by decide +kernel
theorem good111 : Good row111.ts := close _ _ valid111 orbit111 (And.intro good196 (And.intro good196 (And.intro good235 (And.intro good235 (And.intro good196 (And.intro good196 (And.intro good235 (And.intro good235 (And.intro good228 (And.intro good228 (True.intro)))))))))))
def edges112 : List Edge := [⟨14,⟨2,4,1,8,16,32,64⟩,row164.ts⟩,⟨19,⟨2,1,4,16,8,32,64⟩,row198.ts⟩,⟨21,⟨4,1,2,16,8,32,64⟩,row198.ts⟩,⟨26,⟨1,2,4,8,16,32,64⟩,row236.ts⟩,⟨28,⟨1,4,2,8,16,32,64⟩,row236.ts⟩,⟨35,⟨2,1,4,32,8,16,64⟩,row198.ts⟩,⟨37,⟨4,1,2,32,8,16,64⟩,row198.ts⟩,⟨42,⟨1,2,4,8,32,16,64⟩,row236.ts⟩,⟨44,⟨1,4,2,8,32,16,64⟩,row236.ts⟩,⟨67,⟨2,1,4,64,8,16,32⟩,row198.ts⟩,⟨69,⟨4,1,2,64,8,16,32⟩,row198.ts⟩,⟨74,⟨1,2,4,8,64,16,32⟩,row236.ts⟩,⟨76,⟨1,4,2,8,64,16,32⟩,row236.ts⟩]
theorem orbit112 : orbit row112.ts edges112 = true := by decide +kernel
theorem good112 : Good row112.ts := close _ _ valid112 orbit112 (And.intro good164 (And.intro good198 (And.intro good198 (And.intro good236 (And.intro good236 (And.intro good198 (And.intro good198 (And.intro good236 (And.intro good236 (And.intro good198 (And.intro good198 (And.intro good236 (And.intro good236 (True.intro))))))))))))))
def edges113 : List Edge := [⟨14,⟨2,4,8,1,16,32,64⟩,row165.ts⟩,⟨19,⟨2,1,4,16,8,32,64⟩,row200.ts⟩,⟨26,⟨1,2,4,8,16,32,64⟩,row237.ts⟩,⟨28,⟨1,4,2,8,16,32,64⟩,row238.ts⟩,⟨35,⟨2,1,4,32,8,16,64⟩,row200.ts⟩,⟨42,⟨1,2,4,8,32,16,64⟩,row237.ts⟩,⟨44,⟨1,4,2,8,32,16,64⟩,row238.ts⟩,⟨67,⟨1,2,8,4,64,16,32⟩,row202.ts⟩,⟨69,⟨1,4,2,8,64,16,32⟩,row211.ts⟩,⟨70,⟨1,2,4,8,64,16,32⟩,row236.ts⟩,⟨76,⟨1,8,2,4,64,16,32⟩,row240.ts⟩]
theorem orbit113 : orbit row113.ts edges113 = true := by decide +kernel
theorem good113 : Good row113.ts := close _ _ valid113 orbit113 (And.intro good165 (And.intro good200 (And.intro good237 (And.intro good238 (And.intro good200 (And.intro good237 (And.intro good238 (And.intro good202 (And.intro good211 (And.intro good236 (And.intro good240 (True.intro))))))))))))
def edges114 : List Edge := [⟨19,⟨1,2,4,8,16,32,64⟩,row201.ts⟩,⟨25,⟨1,8,2,4,16,32,64⟩,row210.ts⟩,⟨26,⟨1,2,8,4,16,32,64⟩,row235.ts⟩,⟨28,⟨1,4,2,8,16,32,64⟩,row239.ts⟩,⟨35,⟨1,2,8,4,32,16,64⟩,row201.ts⟩,⟨37,⟨1,4,2,8,32,16,64⟩,row210.ts⟩,⟨38,⟨1,2,4,8,32,16,64⟩,row235.ts⟩,⟨44,⟨1,8,2,4,32,16,64⟩,row239.ts⟩,⟨67,⟨1,2,4,8,64,16,32⟩,row229.ts⟩]
theorem orbit114 : orbit row114.ts edges114 = true := by decide +kernel
theorem good114 : Good row114.ts := close _ _ valid114 orbit114 (And.intro good201 (And.intro good210 (And.intro good235 (And.intro good239 (And.intro good201 (And.intro good210 (And.intro good235 (And.intro good239 (And.intro good229 (True.intro))))))))))
def edges115 : List Edge := [⟨14,⟨2,4,8,1,16,32,64⟩,row166.ts⟩,⟨25,⟨1,8,2,4,16,32,64⟩,row212.ts⟩,⟨26,⟨1,2,8,4,16,32,64⟩,row238.ts⟩,⟨28,⟨1,4,8,2,16,64,32⟩,row238.ts⟩,⟨37,⟨1,4,2,8,32,16,64⟩,row212.ts⟩,⟨38,⟨1,2,4,8,32,16,64⟩,row238.ts⟩,⟨44,⟨1,8,4,2,32,64,16⟩,row238.ts⟩,⟨67,⟨1,2,4,8,64,16,32⟩,row212.ts⟩,⟨70,⟨1,4,2,8,64,16,32⟩,row238.ts⟩,⟨74,⟨1,8,2,4,64,32,16⟩,row238.ts⟩]
theorem orbit115 : orbit row115.ts edges115 = true := by decide +kernel
theorem good115 : Good row115.ts := close _ _ valid115 orbit115 (And.intro good166 (And.intro good212 (And.intro good238 (And.intro good238 (And.intro good212 (And.intro good238 (And.intro good238 (And.intro good212 (And.intro good238 (And.intro good238 (True.intro)))))))))))
def edges116 : List Edge := [⟨19,⟨2,1,4,16,8,32,64⟩,row202.ts⟩,⟨21,⟨4,1,2,16,8,32,64⟩,row202.ts⟩,⟨25,⟨1,8,2,4,16,32,64⟩,row213.ts⟩,⟨26,⟨1,2,4,8,16,32,64⟩,row241.ts⟩,⟨28,⟨1,4,2,8,16,32,64⟩,row241.ts⟩,⟨35,⟨1,2,4,8,32,16,64⟩,row227.ts⟩,⟨37,⟨1,4,2,8,32,16,64⟩,row227.ts⟩,⟨67,⟨1,2,4,8,64,16,32⟩,row227.ts⟩,⟨69,⟨1,4,2,8,64,16,32⟩,row227.ts⟩]
theorem orbit116 : orbit row116.ts edges116 = true := by decide +kernel
theorem good116 : Good row116.ts := close _ _ valid116 orbit116 (And.intro good202 (And.intro good202 (And.intro good213 (And.intro good241 (And.intro good241 (And.intro good227 (And.intro good227 (And.intro good227 (And.intro good227 (True.intro))))))))))
def edges117 : List Edge := [⟨19,⟨1,2,4,8,16,32,64⟩,row230.ts⟩,⟨21,⟨1,4,2,8,16,32,64⟩,row230.ts⟩,⟨25,⟨1,8,2,4,16,32,64⟩,row230.ts⟩,⟨35,⟨1,2,4,8,32,16,64⟩,row230.ts⟩,⟨37,⟨1,4,2,8,32,16,64⟩,row230.ts⟩,⟨41,⟨1,8,2,4,32,16,64⟩,row230.ts⟩,⟨67,⟨1,2,4,8,64,16,32⟩,row230.ts⟩,⟨69,⟨1,4,2,8,64,16,32⟩,row230.ts⟩,⟨73,⟨1,8,2,4,64,16,32⟩,row230.ts⟩]
theorem orbit117 : orbit row117.ts edges117 = true := by decide +kernel
theorem good117 : Good row117.ts := close _ _ valid117 orbit117 (And.intro good230 (And.intro good230 (And.intro good230 (And.intro good230 (And.intro good230 (And.intro good230 (And.intro good230 (And.intro good230 (And.intro good230 (True.intro))))))))))
def edges118 : List Edge := [⟨13,⟨1,4,8,2,32,16,64⟩,row182.ts⟩,⟨14,⟨2,1,4,8,16,32,64⟩,row209.ts⟩,⟨21,⟨1,2,4,16,8,32,64⟩,row204.ts⟩,⟨25,⟨1,2,8,16,4,32,64⟩,row204.ts⟩,⟨38,⟨4,1,2,32,8,16,64⟩,row235.ts⟩,⟨42,⟨8,1,2,32,4,16,64⟩,row235.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row242.ts⟩,⟨50,⟨1,2,4,8,16,32,64⟩,row243.ts⟩,⟨69,⟨1,2,4,8,16,32,64⟩,row244.ts⟩,⟨73,⟨1,2,8,4,16,32,64⟩,row244.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row245.ts⟩]
theorem orbit118 : orbit row118.ts edges118 = true := by decide +kernel
theorem good118 : Good row118.ts := close _ _ valid118 orbit118 (And.intro good182 (And.intro good209 (And.intro good204 (And.intro good204 (And.intro good235 (And.intro good235 (And.intro good242 (And.intro good243 (And.intro good244 (And.intro good244 (And.intro good245 (True.intro))))))))))))
def edges119 : List Edge := [⟨13,⟨1,2,4,8,16,32,64⟩,row203.ts⟩,⟨14,⟨2,1,8,4,16,32,64⟩,row203.ts⟩,⟨22,⟨2,1,4,16,8,32,64⟩,row210.ts⟩,⟨25,⟨1,2,8,16,4,32,64⟩,row210.ts⟩,⟨38,⟨4,2,1,32,8,16,64⟩,row235.ts⟩,⟨41,⟨8,1,2,32,4,16,64⟩,row235.ts⟩,⟨49,⟨1,2,4,16,8,32,64⟩,row243.ts⟩,⟨50,⟨2,1,8,16,4,32,64⟩,row243.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row246.ts⟩,⟨73,⟨2,1,8,4,16,32,64⟩,row246.ts⟩]
theorem orbit119 : orbit row119.ts edges119 = true := by decide +kernel
theorem good119 : Good row119.ts := close _ _ valid119 orbit119 (And.intro good203 (And.intro good203 (And.intro good210 (And.intro good210 (And.intro good235 (And.intro good235 (And.intro good243 (And.intro good243 (And.intro good246 (And.intro good246 (True.intro)))))))))))
def edges120 : List Edge := [⟨13,⟨1,2,4,8,16,32,64⟩,row205.ts⟩,⟨14,⟨2,1,4,8,16,32,64⟩,row211.ts⟩,⟨21,⟨1,2,4,16,8,32,64⟩,row205.ts⟩,⟨22,⟨2,1,4,16,8,32,64⟩,row211.ts⟩,⟨25,⟨1,2,8,16,4,32,64⟩,row213.ts⟩,⟨38,⟨4,1,2,32,64,8,16⟩,row228.ts⟩,⟨41,⟨1,2,4,8,16,32,64⟩,row244.ts⟩,⟨49,⟨1,2,4,16,8,32,64⟩,row244.ts⟩,⟨70,⟨4,1,2,64,32,8,16⟩,row228.ts⟩,⟨73,⟨1,2,4,8,16,64,32⟩,row244.ts⟩,⟨81,⟨1,2,4,16,8,64,32⟩,row244.ts⟩]
theorem orbit120 : orbit row120.ts edges120 = true := by decide +kernel
theorem good120 : Good row120.ts := close _ _ valid120 orbit120 (And.intro good205 (And.intro good211 (And.intro good205 (And.intro good211 (And.intro good213 (And.intro good228 (And.intro good244 (And.intro good244 (And.intro good228 (And.intro good244 (And.intro good244 (True.intro))))))))))))
def edges121 : List Edge := [⟨13,⟨1,2,4,8,16,32,64⟩,row206.ts⟩,⟨14,⟨2,1,4,8,16,64,32⟩,row206.ts⟩,⟨21,⟨1,2,4,16,8,32,64⟩,row206.ts⟩,⟨22,⟨2,1,4,16,8,64,32⟩,row206.ts⟩,⟨38,⟨4,2,1,32,64,8,16⟩,row228.ts⟩,⟨42,⟨1,2,4,8,16,32,64⟩,row246.ts⟩,⟨50,⟨1,2,4,16,8,32,64⟩,row246.ts⟩,⟨69,⟨4,1,2,64,32,8,16⟩,row228.ts⟩,⟨73,⟨2,1,4,8,16,64,32⟩,row246.ts⟩,⟨81,⟨2,1,4,16,8,64,32⟩,row246.ts⟩]
theorem orbit121 : orbit row121.ts edges121 = true := by decide +kernel
theorem good121 : Good row121.ts := close _ _ valid121 orbit121 (And.intro good206 (And.intro good206 (And.intro good206 (And.intro good206 (And.intro good228 (And.intro good246 (And.intro good246 (And.intro good228 (And.intro good246 (And.intro good246 (True.intro)))))))))))
def edges122 : List Edge := [⟨13,⟨1,2,4,8,16,32,64⟩,row207.ts⟩,⟨14,⟨2,1,4,8,16,32,64⟩,row212.ts⟩,⟨21,⟨1,2,4,16,8,32,64⟩,row208.ts⟩,⟨25,⟨1,2,8,16,4,64,32⟩,row208.ts⟩,⟨41,⟨1,2,8,4,16,32,64⟩,row244.ts⟩,⟨42,⟨2,1,8,4,16,32,64⟩,row246.ts⟩,⟨49,⟨1,2,4,16,8,32,64⟩,row245.ts⟩,⟨69,⟨1,2,4,8,16,64,32⟩,row244.ts⟩,⟨70,⟨2,1,4,8,16,64,32⟩,row246.ts⟩,⟨81,⟨1,2,8,16,4,64,32⟩,row245.ts⟩]
theorem orbit122 : orbit row122.ts edges122 = true := by decide +kernel
theorem good122 : Good row122.ts := close _ _ valid122 orbit122 (And.intro good207 (And.intro good212 (And.intro good208 (And.intro good208 (And.intro good244 (And.intro good246 (And.intro good245 (And.intro good244 (And.intro good246 (And.intro good245 (True.intro)))))))))))
def edges123 : List Edge := [⟨13,⟨1,4,8,2,64,16,32⟩,row186.ts⟩,⟨14,⟨2,1,4,8,16,32,64⟩,row217.ts⟩,⟨21,⟨1,2,4,16,8,32,64⟩,row216.ts⟩,⟨25,⟨1,2,8,16,4,32,64⟩,row216.ts⟩,⟨37,⟨1,2,4,32,8,16,64⟩,row216.ts⟩,⟨41,⟨1,2,8,32,4,16,64⟩,row216.ts⟩,⟨49,⟨1,2,16,32,4,8,64⟩,row219.ts⟩,⟨67,⟨1,2,64,4,8,16,32⟩,row177.ts⟩,⟨70,⟨4,1,2,64,8,16,32⟩,row236.ts⟩,⟨74,⟨8,1,2,64,4,16,32⟩,row236.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row247.ts⟩,⟨82,⟨1,2,4,8,16,32,64⟩,row248.ts⟩,⟨97,⟨1,2,4,8,32,16,64⟩,row247.ts⟩,⟨98,⟨1,2,4,8,32,16,64⟩,row248.ts⟩]
theorem orbit123 : orbit row123.ts edges123 = true := by decide +kernel
theorem good123 : Good row123.ts := close _ _ valid123 orbit123 (And.intro good186 (And.intro good217 (And.intro good216 (And.intro good216 (And.intro good216 (And.intro good216 (And.intro good219 (And.intro good177 (And.intro good236 (And.intro good236 (And.intro good247 (And.intro good248 (And.intro good247 (And.intro good248 (True.intro)))))))))))))))
def edges124 : List Edge := [⟨13,⟨1,4,2,8,64,16,32⟩,row205.ts⟩,⟨14,⟨2,8,1,4,64,16,32⟩,row205.ts⟩,⟨22,⟨2,1,4,16,8,32,64⟩,row218.ts⟩,⟨25,⟨1,2,8,16,4,32,64⟩,row218.ts⟩,⟨38,⟨2,1,4,32,8,16,64⟩,row218.ts⟩,⟨41,⟨1,2,8,32,4,16,64⟩,row218.ts⟩,⟨67,⟨1,2,64,4,8,16,32⟩,row192.ts⟩,⟨70,⟨4,2,1,64,8,16,32⟩,row236.ts⟩,⟨73,⟨8,1,2,64,4,16,32⟩,row236.ts⟩,⟨81,⟨1,2,4,16,8,32,64⟩,row248.ts⟩,⟨82,⟨2,1,8,16,4,32,64⟩,row248.ts⟩,⟨97,⟨1,2,4,32,8,16,64⟩,row248.ts⟩,⟨98,⟨2,1,8,32,4,16,64⟩,row248.ts⟩]
theorem orbit124 : orbit row124.ts edges124 = true := by decide +kernel
theorem good124 : Good row124.ts := close _ _ valid124 orbit124 (And.intro good205 (And.intro good205 (And.intro good218 (And.intro good218 (And.intro good218 (And.intro good218 (And.intro good192 (And.intro good236 (And.intro good236 (And.intro good248 (And.intro good248 (And.intro good248 (And.intro good248 (True.intro))))))))))))))
def edges125 : List Edge := [⟨13,⟨1,4,8,2,32,16,64⟩,row185.ts⟩,⟨21,⟨1,4,16,2,32,8,64⟩,row185.ts⟩,⟨25,⟨1,8,16,2,32,4,64⟩,row185.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row242.ts⟩,⟨35,⟨1,2,32,4,8,16,64⟩,row174.ts⟩,⟨38,⟨4,1,2,32,8,16,64⟩,row233.ts⟩,⟨42,⟨8,1,2,32,4,16,64⟩,row233.ts⟩,⟨50,⟨16,1,2,32,4,8,64⟩,row233.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row247.ts⟩,⟨69,⟨1,2,4,8,16,32,64⟩,row249.ts⟩,⟨73,⟨1,2,8,4,16,32,64⟩,row249.ts⟩,⟨81,⟨1,2,16,4,8,32,64⟩,row249.ts⟩,⟨97,⟨1,32,4,8,16,64,2⟩,row247.ts⟩,⟨98,⟨1,2,4,8,16,32,64⟩,row250.ts⟩]
theorem orbit125 : orbit row125.ts edges125 = true := by decide +kernel
theorem good125 : Good row125.ts := close _ _ valid125 orbit125 (And.intro good185 (And.intro good185 (And.intro good185 (And.intro good242 (And.intro good174 (And.intro good233 (And.intro good233 (And.intro good233 (And.intro good247 (And.intro good249 (And.intro good249 (And.intro good249 (And.intro good247 (And.intro good250 (True.intro)))))))))))))))
def edges126 : List Edge := [⟨14,⟨2,1,4,8,16,32,64⟩,row224.ts⟩,⟨21,⟨1,4,2,16,32,8,64⟩,row204.ts⟩,⟨25,⟨1,8,2,16,32,4,64⟩,row204.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row243.ts⟩,⟨35,⟨1,2,32,4,8,16,64⟩,row175.ts⟩,⟨38,⟨4,1,2,32,8,16,64⟩,row234.ts⟩,⟨42,⟨8,1,2,32,4,16,64⟩,row234.ts⟩,⟨49,⟨16,1,2,32,4,8,64⟩,row233.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row248.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row251.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row252.ts⟩,⟨98,⟨1,2,4,8,16,32,64⟩,row253.ts⟩]
theorem orbit126 : orbit row126.ts edges126 = true := by decide +kernel
theorem good126 : Good row126.ts := close _ _ valid126 orbit126 (And.intro good224 (And.intro good204 (And.intro good204 (And.intro good243 (And.intro good175 (And.intro good234 (And.intro good234 (And.intro good233 (And.intro good248 (And.intro good251 (And.intro good252 (And.intro good253 (True.intro)))))))))))))
def edges127 : List Edge := [⟨13,⟨1,4,8,2,32,64,16⟩,row180.ts⟩,⟨14,⟨2,1,4,8,16,32,64⟩,row225.ts⟩,⟨21,⟨1,4,2,16,32,64,8⟩,row216.ts⟩,⟨25,⟨1,2,8,16,4,32,64⟩,row221.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row244.ts⟩,⟨35,⟨1,2,32,4,8,16,64⟩,row180.ts⟩,⟨38,⟨4,1,2,32,64,8,16⟩,row225.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row249.ts⟩,⟨67,⟨1,2,4,64,8,16,32⟩,row216.ts⟩,⟨73,⟨1,4,2,32,64,8,16⟩,row249.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row254.ts⟩,⟨97,⟨1,4,32,64,2,8,16⟩,row221.ts⟩,⟨98,⟨1,4,2,32,64,8,16⟩,row244.ts⟩]
theorem orbit127 : orbit row127.ts edges127 = true := by decide +kernel
theorem good127 : Good row127.ts := close _ _ valid127 orbit127 (And.intro good180 (And.intro good225 (And.intro good216 (And.intro good221 (And.intro good244 (And.intro good180 (And.intro good225 (And.intro good249 (And.intro good216 (And.intro good249 (And.intro good254 (And.intro good221 (And.intro good244 (True.intro))))))))))))))
def edges128 : List Edge := [⟨13,⟨1,4,8,2,32,16,64⟩,row188.ts⟩,⟨21,⟨1,2,4,16,8,32,64⟩,row220.ts⟩,⟨25,⟨1,2,8,16,4,32,64⟩,row220.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row245.ts⟩,⟨35,⟨1,2,32,4,8,16,64⟩,row181.ts⟩,⟨49,⟨1,2,16,4,8,32,64⟩,row249.ts⟩,⟨50,⟨1,2,4,8,16,32,64⟩,row251.ts⟩,⟨67,⟨1,2,16,64,4,8,32⟩,row219.ts⟩,⟨69,⟨1,2,4,8,16,32,64⟩,row254.ts⟩,⟨73,⟨1,2,8,4,16,32,64⟩,row254.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row255.ts⟩,⟨98,⟨1,2,4,8,16,32,64⟩,row256.ts⟩]
theorem orbit128 : orbit row128.ts edges128 = true := by decide +kernel
theorem good128 : Good row128.ts := close _ _ valid128 orbit128 (And.intro good188 (And.intro good220 (And.intro good220 (And.intro good245 (And.intro good181 (And.intro good249 (And.intro good251 (And.intro good219 (And.intro good254 (And.intro good254 (And.intro good255 (And.intro good256 (True.intro)))))))))))))
def edges129 : List Edge := [⟨13,⟨1,4,8,2,32,16,64⟩,row187.ts⟩,⟨21,⟨1,4,2,16,32,8,64⟩,row221.ts⟩,⟨25,⟨1,8,2,16,32,4,64⟩,row221.ts⟩,⟨35,⟨1,2,32,4,8,16,64⟩,row178.ts⟩,⟨38,⟨4,1,2,32,8,16,64⟩,row237.ts⟩,⟨42,⟨8,1,2,32,4,16,64⟩,row237.ts⟩,⟨49,⟨1,32,4,8,16,64,2⟩,row247.ts⟩,⟨50,⟨1,2,4,8,16,32,64⟩,row252.ts⟩,⟨67,⟨1,2,4,8,64,16,32⟩,row247.ts⟩,⟨69,⟨1,4,32,64,2,8,16⟩,row221.ts⟩,⟨73,⟨1,8,32,64,2,4,16⟩,row221.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row255.ts⟩,⟨98,⟨1,32,4,8,64,2,16⟩,row252.ts⟩]
theorem orbit129 : orbit row129.ts edges129 = true := by decide +kernel
theorem good129 : Good row129.ts := close _ _ valid129 orbit129 (And.intro good187 (And.intro good221 (And.intro good221 (And.intro good178 (And.intro good237 (And.intro good237 (And.intro good247 (And.intro good252 (And.intro good247 (And.intro good221 (And.intro good221 (And.intro good255 (And.intro good252 (True.intro))))))))))))))
def edges130 : List Edge := [⟨14,⟨2,1,4,8,16,32,64⟩,row226.ts⟩,⟨35,⟨1,2,32,4,8,16,64⟩,row179.ts⟩,⟨38,⟨4,1,2,32,8,16,64⟩,row238.ts⟩,⟨42,⟨8,1,2,32,4,16,64⟩,row238.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row250.ts⟩,⟨50,⟨1,2,4,8,16,32,64⟩,row253.ts⟩,⟨67,⟨1,2,4,8,64,16,32⟩,row248.ts⟩,⟨69,⟨1,4,2,32,64,8,16⟩,row244.ts⟩,⟨73,⟨1,8,2,32,64,4,16⟩,row244.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row256.ts⟩,⟨97,⟨1,32,4,8,64,2,16⟩,row252.ts⟩]
theorem orbit130 : orbit row130.ts edges130 = true := by decide +kernel
theorem good130 : Good row130.ts := close _ _ valid130 orbit130 (And.intro good226 (And.intro good179 (And.intro good238 (And.intro good238 (And.intro good250 (And.intro good253 (And.intro good248 (And.intro good244 (And.intro good244 (And.intro good256 (And.intro good252 (True.intro))))))))))))
def edges131 : List Edge := [⟨13,⟨1,4,2,8,32,16,64⟩,row206.ts⟩,⟨14,⟨2,8,1,4,32,16,64⟩,row207.ts⟩,⟨22,⟨2,1,4,16,8,64,32⟩,row222.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row246.ts⟩,⟨35,⟨1,2,32,4,8,16,64⟩,row194.ts⟩,⟨38,⟨4,2,1,32,64,8,16⟩,row225.ts⟩,⟨50,⟨2,1,8,16,4,32,64⟩,row251.ts⟩,⟨67,⟨2,1,4,64,8,16,32⟩,row218.ts⟩,⟨73,⟨1,2,4,8,16,32,64⟩,row257.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row258.ts⟩,⟨98,⟨1,2,4,8,16,32,64⟩,row259.ts⟩]
theorem orbit131 : orbit row131.ts edges131 = true := by decide +kernel
theorem good131 : Good row131.ts := close _ _ valid131 orbit131 (And.intro good206 (And.intro good207 (And.intro good222 (And.intro good246 (And.intro good194 (And.intro good225 (And.intro good251 (And.intro good218 (And.intro good257 (And.intro good258 (And.intro good259 (True.intro))))))))))))
def edges132 : List Edge := [⟨13,⟨1,4,2,8,32,16,64⟩,row208.ts⟩,⟨25,⟨1,2,8,16,4,32,64⟩,row227.ts⟩,⟨35,⟨1,2,32,4,8,16,64⟩,row193.ts⟩,⟨38,⟨4,2,1,32,8,16,64⟩,row238.ts⟩,⟨41,⟨8,1,2,32,4,16,64⟩,row237.ts⟩,⟨49,⟨1,2,4,16,8,32,64⟩,row252.ts⟩,⟨50,⟨2,1,8,16,4,32,64⟩,row253.ts⟩,⟨67,⟨1,2,4,64,8,16,32⟩,row248.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row258.ts⟩,⟨73,⟨2,1,8,4,16,32,64⟩,row259.ts⟩,⟨98,⟨1,2,4,8,16,32,64⟩,row260.ts⟩]
theorem orbit132 : orbit row132.ts edges132 = true := by decide +kernel
theorem good132 : Good row132.ts := close _ _ valid132 orbit132 (And.intro good208 (And.intro good227 (And.intro good193 (And.intro good238 (And.intro good237 (And.intro good252 (And.intro good253 (And.intro good248 (And.intro good258 (And.intro good259 (And.intro good260 (True.intro))))))))))))
def edges133 : List Edge := [⟨13,⟨1,4,2,8,32,16,64⟩,row222.ts⟩,⟨21,⟨1,4,2,16,32,8,64⟩,row222.ts⟩,⟨35,⟨1,32,2,4,64,8,16⟩,row205.ts⟩,⟨38,⟨4,2,1,32,64,8,16⟩,row211.ts⟩,⟨42,⟨1,2,4,8,16,32,64⟩,row258.ts⟩,⟨50,⟨1,2,4,16,8,32,64⟩,row258.ts⟩,⟨67,⟨2,1,4,64,8,16,32⟩,row217.ts⟩,⟨69,⟨4,1,64,2,32,8,16⟩,row202.ts⟩,⟨73,⟨2,1,4,8,16,64,32⟩,row259.ts⟩,⟨81,⟨2,1,4,16,8,64,32⟩,row259.ts⟩,⟨98,⟨1,2,4,8,16,32,64⟩,row261.ts⟩]
theorem orbit133 : orbit row133.ts edges133 = true := by decide +kernel
theorem good133 : Good row133.ts := close _ _ valid133 orbit133 (And.intro good222 (And.intro good222 (And.intro good205 (And.intro good211 (And.intro good258 (And.intro good258 (And.intro good217 (And.intro good202 (And.intro good259 (And.intro good259 (And.intro good261 (True.intro))))))))))))
def edges134 : List Edge := [⟨13,⟨1,4,8,2,32,64,16⟩,row220.ts⟩,⟨21,⟨1,2,4,16,8,32,64⟩,row223.ts⟩,⟨25,⟨1,2,8,16,4,64,32⟩,row223.ts⟩,⟨35,⟨1,2,32,4,8,16,64⟩,row216.ts⟩,⟨41,⟨1,8,32,64,2,4,16⟩,row221.ts⟩,⟨42,⟨2,1,8,4,16,32,64⟩,row259.ts⟩,⟨49,⟨1,2,4,16,8,32,64⟩,row255.ts⟩,⟨67,⟨1,2,64,8,4,16,32⟩,row216.ts⟩,⟨69,⟨1,4,64,32,2,8,16⟩,row221.ts⟩,⟨70,⟨2,1,4,8,16,64,32⟩,row259.ts⟩,⟨81,⟨1,2,8,16,4,64,32⟩,row255.ts⟩,⟨98,⟨1,2,4,8,16,32,64⟩,row262.ts⟩]
theorem orbit134 : orbit row134.ts edges134 = true := by decide +kernel
theorem good134 : Good row134.ts := close _ _ valid134 orbit134 (And.intro good220 (And.intro good223 (And.intro good223 (And.intro good216 (And.intro good221 (And.intro good259 (And.intro good255 (And.intro good216 (And.intro good221 (And.intro good259 (And.intro good255 (And.intro good262 (True.intro)))))))))))))
def edges135 : List Edge := [⟨14,⟨2,1,4,8,16,32,64⟩,row229.ts⟩,⟨35,⟨1,2,32,4,8,16,64⟩,row218.ts⟩,⟨41,⟨1,8,2,32,64,4,16⟩,row244.ts⟩,⟨42,⟨2,1,8,4,16,32,64⟩,row258.ts⟩,⟨49,⟨1,2,4,16,8,32,64⟩,row256.ts⟩,⟨67,⟨1,2,64,8,4,16,32⟩,row218.ts⟩,⟨69,⟨1,4,2,64,32,8,16⟩,row244.ts⟩,⟨70,⟨2,1,4,8,16,64,32⟩,row258.ts⟩,⟨81,⟨1,2,8,16,4,64,32⟩,row256.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row262.ts⟩]
theorem orbit135 : orbit row135.ts edges135 = true := by decide +kernel
theorem good135 : Good row135.ts := close _ _ valid135 orbit135 (And.intro good229 (And.intro good218 (And.intro good244 (And.intro good258 (And.intro good256 (And.intro good218 (And.intro good244 (And.intro good258 (And.intro good256 (And.intro good262 (True.intro)))))))))))
def edges136 : List Edge := [⟨35,⟨1,32,2,4,64,8,16⟩,row198.ts⟩,⟨38,⟨4,32,1,2,64,8,16⟩,row240.ts⟩,⟨41,⟨1,32,4,8,64,2,16⟩,row252.ts⟩,⟨42,⟨1,2,4,8,16,32,64⟩,row260.ts⟩,⟨49,⟨1,32,4,16,64,2,8⟩,row252.ts⟩,⟨50,⟨1,2,4,16,8,32,64⟩,row260.ts⟩,⟨67,⟨64,1,2,32,4,8,16⟩,row236.ts⟩,⟨69,⟨1,4,32,64,2,8,16⟩,row213.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row261.ts⟩,⟨73,⟨1,2,4,8,16,32,64⟩,row262.ts⟩,⟨81,⟨1,2,4,16,8,32,64⟩,row262.ts⟩]
theorem orbit136 : orbit row136.ts edges136 = true := by decide +kernel
theorem good136 : Good row136.ts := close _ _ valid136 orbit136 (And.intro good198 (And.intro good240 (And.intro good252 (And.intro good260 (And.intro good252 (And.intro good260 (And.intro good236 (And.intro good213 (And.intro good261 (And.intro good262 (And.intro good262 (True.intro))))))))))))
def edges137 : List Edge := [⟨14,⟨2,1,4,8,16,32,64⟩,row239.ts⟩,⟨22,⟨4,1,2,16,8,32,64⟩,row239.ts⟩,⟨26,⟨8,1,2,16,4,32,64⟩,row239.ts⟩,⟨28,⟨16,1,4,8,2,32,64⟩,row239.ts⟩,⟨35,⟨1,2,4,8,32,16,64⟩,row243.ts⟩,⟨37,⟨1,4,2,16,32,8,64⟩,row243.ts⟩,⟨41,⟨1,8,2,16,32,4,64⟩,row243.ts⟩,⟨49,⟨1,16,4,8,32,2,64⟩,row243.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row263.ts⟩]
theorem orbit137 : orbit row137.ts edges137 = true := by decide +kernel
theorem good137 : Good row137.ts := close _ _ valid137 orbit137 (And.intro good239 (And.intro good239 (And.intro good239 (And.intro good239 (And.intro good243 (And.intro good243 (And.intro good243 (And.intro good243 (And.intro good263 (True.intro))))))))))
def edges138 : List Edge := [⟨13,⟨1,4,8,2,16,32,64⟩,row183.ts⟩,⟨14,⟨2,1,4,8,16,32,64⟩,row240.ts⟩,⟨22,⟨4,1,2,16,8,32,64⟩,row241.ts⟩,⟨26,⟨8,1,2,16,4,32,64⟩,row241.ts⟩,⟨28,⟨16,1,4,8,2,32,64⟩,row240.ts⟩,⟨37,⟨1,4,2,16,32,8,64⟩,row253.ts⟩,⟨41,⟨1,8,2,16,32,4,64⟩,row253.ts⟩,⟨69,⟨1,4,2,16,64,8,32⟩,row253.ts⟩,⟨73,⟨1,8,2,16,64,4,32⟩,row253.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row264.ts⟩]
theorem orbit138 : orbit row138.ts edges138 = true := by decide +kernel
theorem good138 : Good row138.ts := close _ _ valid138 orbit138 (And.intro good183 (And.intro good240 (And.intro good241 (And.intro good241 (And.intro good240 (And.intro good253 (And.intro good253 (And.intro good253 (And.intro good253 (And.intro good264 (True.intro)))))))))))
def edges139 : List Edge := [⟨13,⟨1,4,8,2,16,32,64⟩,row184.ts⟩,⟨35,⟨1,2,4,8,32,16,64⟩,row245.ts⟩,⟨37,⟨1,4,2,16,32,8,64⟩,row251.ts⟩,⟨41,⟨1,8,2,16,32,4,64⟩,row251.ts⟩,⟨49,⟨1,16,4,8,32,2,64⟩,row245.ts⟩,⟨50,⟨1,2,4,8,16,32,64⟩,row263.ts⟩,⟨69,⟨1,4,2,16,64,8,32⟩,row256.ts⟩,⟨73,⟨1,8,2,16,64,4,32⟩,row256.ts⟩,⟨76,⟨1,2,4,8,16,32,64⟩,row264.ts⟩]
theorem orbit139 : orbit row139.ts edges139 = true := by decide +kernel
theorem good139 : Good row139.ts := close _ _ valid139 orbit139 (And.intro good184 (And.intro good245 (And.intro good251 (And.intro good251 (And.intro good245 (And.intro good263 (And.intro good256 (And.intro good256 (And.intro good264 (True.intro))))))))))
def edges140 : List Edge := [⟨13,⟨1,4,8,2,16,32,64⟩,row190.ts⟩,⟨14,⟨2,8,4,1,16,32,64⟩,row189.ts⟩,⟨19,⟨1,2,16,4,8,32,64⟩,row190.ts⟩,⟨22,⟨4,16,2,1,8,32,64⟩,row189.ts⟩,⟨41,⟨1,2,4,8,16,32,64⟩,row265.ts⟩,⟨44,⟨1,2,4,8,16,32,64⟩,row266.ts⟩,⟨49,⟨1,4,2,16,8,32,64⟩,row265.ts⟩,⟨50,⟨1,4,2,16,8,32,64⟩,row266.ts⟩,⟨70,⟨2,4,1,32,64,8,16⟩,row261.ts⟩,⟨76,⟨1,2,4,8,16,32,64⟩,row267.ts⟩,⟨82,⟨1,4,2,16,8,32,64⟩,row267.ts⟩]
theorem orbit140 : orbit row140.ts edges140 = true := by decide +kernel
theorem good140 : Good row140.ts := close _ _ valid140 orbit140 (And.intro good190 (And.intro good189 (And.intro good190 (And.intro good189 (And.intro good265 (And.intro good266 (And.intro good265 (And.intro good266 (And.intro good261 (And.intro good267 (And.intro good267 (True.intro))))))))))))
def edges141 : List Edge := [⟨13,⟨1,4,8,2,16,32,64⟩,row203.ts⟩,⟨14,⟨2,4,8,1,32,16,64⟩,row203.ts⟩,⟨19,⟨1,2,16,4,8,32,64⟩,row201.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row265.ts⟩,⟨35,⟨1,2,32,8,4,16,64⟩,row201.ts⟩,⟨44,⟨1,2,8,4,32,16,64⟩,row265.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row268.ts⟩,⟨50,⟨2,1,4,8,32,16,64⟩,row268.ts⟩,⟨67,⟨1,2,4,8,64,16,32⟩,row257.ts⟩,⟨76,⟨1,2,4,8,16,32,64⟩,row269.ts⟩]
theorem orbit141 : orbit row141.ts edges141 = true := by decide +kernel
theorem good141 : Good row141.ts := close _ _ valid141 orbit141 (And.intro good203 (And.intro good203 (And.intro good201 (And.intro good265 (And.intro good201 (And.intro good265 (And.intro good268 (And.intro good268 (And.intro good257 (And.intro good269 (True.intro)))))))))))
def edges142 : List Edge := [⟨13,⟨1,4,2,8,16,32,64⟩,row209.ts⟩,⟨14,⟨2,4,8,1,32,16,64⟩,row196.ts⟩,⟨22,⟨4,2,1,16,32,8,64⟩,row224.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row266.ts⟩,⟨35,⟨2,1,4,32,8,16,64⟩,row210.ts⟩,⟨41,⟨1,2,8,4,32,16,64⟩,row265.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row270.ts⟩,⟨50,⟨2,4,1,32,8,16,64⟩,row268.ts⟩,⟨70,⟨2,4,1,32,64,8,16⟩,row258.ts⟩,⟨76,⟨1,2,4,8,16,32,64⟩,row271.ts⟩]
theorem orbit142 : orbit row142.ts edges142 = true := by decide +kernel
theorem good142 : Good row142.ts := close _ _ valid142 orbit142 (And.intro good209 (And.intro good196 (And.intro good224 (And.intro good266 (And.intro good210 (And.intro good265 (And.intro good270 (And.intro good268 (And.intro good258 (And.intro good271 (True.intro)))))))))))
def edges143 : List Edge := [⟨14,⟨2,8,4,1,16,32,64⟩,row204.ts⟩,⟨19,⟨2,1,16,8,4,32,64⟩,row197.ts⟩,⟨22,⟨2,4,16,32,1,8,64⟩,row197.ts⟩,⟨28,⟨1,4,2,16,8,32,64⟩,row266.ts⟩,⟨35,⟨2,32,1,4,16,8,64⟩,row204.ts⟩,⟨41,⟨2,1,4,8,32,16,64⟩,row268.ts⟩,⟨44,⟨2,4,1,32,8,16,64⟩,row268.ts⟩,⟨49,⟨4,1,2,16,32,8,64⟩,row266.ts⟩,⟨67,⟨1,2,4,8,64,16,32⟩,row259.ts⟩,⟨70,⟨4,2,1,32,64,16,8⟩,row259.ts⟩,⟨82,⟨2,16,8,32,64,1,4⟩,row262.ts⟩]
theorem orbit143 : orbit row143.ts edges143 = true := by decide +kernel
theorem good143 : Good row143.ts := close _ _ valid143 orbit143 (And.intro good204 (And.intro good197 (And.intro good197 (And.intro good266 (And.intro good204 (And.intro good268 (And.intro good268 (And.intro good266 (And.intro good259 (And.intro good259 (And.intro good262 (True.intro))))))))))))
def edges144 : List Edge := [⟨13,⟨1,4,2,8,16,32,64⟩,row212.ts⟩,⟨14,⟨2,8,4,1,16,32,64⟩,row206.ts⟩,⟨22,⟨4,2,1,16,32,8,64⟩,row226.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row267.ts⟩,⟨41,⟨1,2,4,8,16,32,64⟩,row269.ts⟩,⟨44,⟨1,2,4,8,16,32,64⟩,row271.ts⟩,⟨67,⟨1,2,4,8,64,16,32⟩,row246.ts⟩,⟨70,⟨2,4,1,64,32,8,16⟩,row258.ts⟩,⟨82,⟨1,2,4,8,16,32,64⟩,row272.ts⟩]
theorem orbit144 : orbit row144.ts edges144 = true := by decide +kernel
theorem good144 : Good row144.ts := close _ _ valid144 orbit144 (And.intro good212 (And.intro good206 (And.intro good226 (And.intro good267 (And.intro good269 (And.intro good271 (And.intro good246 (And.intro good258 (And.intro good272 (True.intro))))))))))
def edges145 : List Edge := [⟨14,⟨2,8,4,1,16,32,64⟩,row208.ts⟩,⟨19,⟨2,1,16,8,4,64,32⟩,row200.ts⟩,⟨22,⟨4,2,16,1,32,8,64⟩,row225.ts⟩,⟨28,⟨1,4,2,16,8,32,64⟩,row267.ts⟩,⟨35,⟨2,1,4,32,8,16,64⟩,row227.ts⟩,⟨49,⟨4,1,2,16,32,8,64⟩,row271.ts⟩,⟨50,⟨2,16,8,32,64,1,4⟩,row262.ts⟩,⟨67,⟨2,1,8,64,4,16,32⟩,row251.ts⟩,⟨70,⟨4,2,1,64,32,16,8⟩,row259.ts⟩,⟨76,⟨1,2,4,8,16,32,64⟩,row272.ts⟩]
theorem orbit145 : orbit row145.ts edges145 = true := by decide +kernel
theorem good145 : Good row145.ts := close _ _ valid145 orbit145 (And.intro good208 (And.intro good200 (And.intro good225 (And.intro good267 (And.intro good227 (And.intro good271 (And.intro good262 (And.intro good251 (And.intro good259 (And.intro good272 (True.intro)))))))))))
def edges146 : List Edge := [⟨13,⟨1,4,8,2,16,32,64⟩,row210.ts⟩,⟨22,⟨4,2,1,16,8,32,64⟩,row239.ts⟩,⟨25,⟨8,1,16,2,4,32,64⟩,row235.ts⟩,⟨28,⟨4,16,1,8,2,32,64⟩,row265.ts⟩,⟨35,⟨1,2,4,32,8,16,64⟩,row243.ts⟩,⟨38,⟨1,2,4,8,16,32,64⟩,row270.ts⟩,⟨41,⟨1,8,2,32,4,16,64⟩,row268.ts⟩,⟨50,⟨1,2,4,8,16,32,64⟩,row273.ts⟩,⟨73,⟨2,1,8,4,16,64,32⟩,row272.ts⟩]
theorem orbit146 : orbit row146.ts edges146 = true := by decide +kernel
theorem good146 : Good row146.ts := close _ _ valid146 orbit146 (And.intro good210 (And.intro good239 (And.intro good235 (And.intro good265 (And.intro good243 (And.intro good270 (And.intro good268 (And.intro good273 (And.intro good272 (True.intro))))))))))
def edges147 : List Edge := [⟨13,⟨1,4,8,2,16,32,64⟩,row211.ts⟩,⟨14,⟨2,8,4,1,16,32,64⟩,row211.ts⟩,⟨22,⟨4,2,1,16,8,32,64⟩,row241.ts⟩,⟨25,⟨8,1,2,16,4,32,64⟩,row241.ts⟩,⟨28,⟨4,8,16,32,64,1,2⟩,row261.ts⟩,⟨38,⟨1,2,4,8,16,32,64⟩,row271.ts⟩,⟨41,⟨2,1,8,4,16,32,64⟩,row271.ts⟩,⟨70,⟨1,2,4,8,16,64,32⟩,row271.ts⟩,⟨73,⟨2,1,8,4,16,64,32⟩,row271.ts⟩]
theorem orbit147 : orbit row147.ts edges147 = true := by decide +kernel
theorem good147 : Good row147.ts := close _ _ valid147 orbit147 (And.intro good211 (And.intro good211 (And.intro good241 (And.intro good241 (And.intro good261 (And.intro good271 (And.intro good271 (And.intro good271 (And.intro good271 (True.intro))))))))))
def edges148 : List Edge := [⟨19,⟨1,2,16,4,8,32,64⟩,row195.ts⟩,⟨22,⟨4,2,16,1,8,32,64⟩,row234.ts⟩,⟨25,⟨8,1,16,2,4,32,64⟩,row234.ts⟩,⟨28,⟨4,1,16,2,8,32,64⟩,row266.ts⟩,⟨35,⟨32,1,2,16,4,8,64⟩,row234.ts⟩,⟨38,⟨4,1,2,16,32,8,64⟩,row266.ts⟩,⟨41,⟨8,2,1,16,32,4,64⟩,row266.ts⟩,⟨44,⟨1,2,4,8,16,32,64⟩,row273.ts⟩,⟨67,⟨1,2,4,8,64,16,32⟩,row260.ts⟩,⟨81,⟨1,16,4,32,64,2,8⟩,row260.ts⟩,⟨82,⟨2,16,8,32,64,1,4⟩,row260.ts⟩]
theorem orbit148 : orbit row148.ts edges148 = true := by decide +kernel
theorem good148 : Good row148.ts := close _ _ valid148 orbit148 (And.intro good195 (And.intro good234 (And.intro good234 (And.intro good266 (And.intro good234 (And.intro good266 (And.intro good266 (And.intro good273 (And.intro good260 (And.intro good260 (And.intro good260 (True.intro))))))))))))
def edges149 : List Edge := [⟨19,⟨1,2,16,4,8,32,64⟩,row199.ts⟩,⟨22,⟨4,2,16,1,8,64,32⟩,row238.ts⟩,⟨25,⟨8,1,16,2,4,32,64⟩,row238.ts⟩,⟨28,⟨4,1,16,2,8,32,64⟩,row267.ts⟩,⟨35,⟨1,2,4,32,8,16,64⟩,row253.ts⟩,⟨38,⟨4,1,2,16,32,8,64⟩,row271.ts⟩,⟨50,⟨2,16,8,32,64,1,4⟩,row260.ts⟩,⟨67,⟨2,1,8,64,4,16,32⟩,row253.ts⟩,⟨73,⟨8,2,1,16,64,4,32⟩,row271.ts⟩,⟨81,⟨1,16,4,64,32,2,8⟩,row260.ts⟩]
theorem orbit149 : orbit row149.ts edges149 = true := by decide +kernel
theorem good149 : Good row149.ts := close _ _ valid149 orbit149 (And.intro good199 (And.intro good238 (And.intro good238 (And.intro good267 (And.intro good253 (And.intro good271 (And.intro good260 (And.intro good253 (And.intro good271 (And.intro good260 (True.intro)))))))))))
def edges150 : List Edge := [⟨14,⟨2,4,1,8,32,16,64⟩,row229.ts⟩,⟨22,⟨4,2,1,16,32,8,64⟩,row229.ts⟩,⟨26,⟨1,2,4,8,16,32,64⟩,row272.ts⟩,⟨28,⟨1,4,2,16,8,32,64⟩,row272.ts⟩,⟨67,⟨1,2,4,64,8,16,32⟩,row246.ts⟩,⟨69,⟨1,4,2,64,16,8,32⟩,row246.ts⟩,⟨70,⟨2,4,1,64,32,8,16⟩,row257.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row274.ts⟩]
theorem orbit150 : orbit row150.ts edges150 = true := by decide +kernel
theorem good150 : Good row150.ts := close _ _ valid150 orbit150 (And.intro good229 (And.intro good229 (And.intro good272 (And.intro good272 (And.intro good246 (And.intro good246 (And.intro good257 (And.intro good274 (True.intro)))))))))
def edges151 : List Edge := [⟨19,⟨1,2,16,4,8,64,32⟩,row222.ts⟩,⟨25,⟨1,8,16,2,32,4,64⟩,row244.ts⟩,⟨26,⟨8,2,1,16,32,4,64⟩,row271.ts⟩,⟨28,⟨4,1,16,2,8,64,32⟩,row272.ts⟩,⟨35,⟨1,2,32,8,4,16,64⟩,row227.ts⟩,⟨37,⟨1,4,2,32,16,8,64⟩,row245.ts⟩,⟨49,⟨16,1,32,4,64,2,8⟩,row259.ts⟩,⟨67,⟨1,2,4,64,8,16,32⟩,row256.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row275.ts⟩]
theorem orbit151 : orbit row151.ts edges151 = true := by decide +kernel
theorem good151 : Good row151.ts := close _ _ valid151 orbit151 (And.intro good222 (And.intro good244 (And.intro good271 (And.intro good272 (And.intro good227 (And.intro good245 (And.intro good259 (And.intro good256 (And.intro good275 (True.intro))))))))))
def edges152 : List Edge := [⟨13,⟨1,4,8,2,16,32,64⟩,row223.ts⟩,⟨19,⟨1,2,16,4,8,64,32⟩,row223.ts⟩,⟨25,⟨1,8,16,2,32,4,64⟩,row254.ts⟩,⟨35,⟨1,2,32,8,4,64,16⟩,row223.ts⟩,⟨37,⟨1,4,32,2,16,8,64⟩,row254.ts⟩,⟨49,⟨1,16,32,64,4,8,2⟩,row223.ts⟩,⟨50,⟨1,2,4,8,16,32,64⟩,row275.ts⟩,⟨67,⟨1,2,64,4,8,16,32⟩,row254.ts⟩,⟨69,⟨1,4,64,16,2,32,8⟩,row223.ts⟩,⟨73,⟨1,8,64,32,2,16,4⟩,row223.ts⟩,⟨76,⟨1,4,2,16,8,64,32⟩,row275.ts⟩]
theorem orbit152 : orbit row152.ts edges152 = true := by decide +kernel
theorem good152 : Good row152.ts := close _ _ valid152 orbit152 (And.intro good223 (And.intro good223 (And.intro good254 (And.intro good223 (And.intro good254 (And.intro good223 (And.intro good275 (And.intro good254 (And.intro good223 (And.intro good223 (And.intro good275 (True.intro))))))))))))
def edges153 : List Edge := [⟨25,⟨1,2,4,8,16,32,64⟩,row263.ts⟩,⟨35,⟨2,1,32,4,8,16,64⟩,row246.ts⟩,⟨37,⟨4,1,32,2,16,8,64⟩,row246.ts⟩,⟨38,⟨2,4,1,32,8,16,64⟩,row269.ts⟩,⟨41,⟨8,1,32,2,4,64,16⟩,row272.ts⟩,⟨49,⟨16,1,32,4,2,64,8⟩,row272.ts⟩,⟨70,⟨1,2,4,8,16,64,32⟩,row274.ts⟩]
theorem orbit153 : orbit row153.ts edges153 = true := by decide +kernel
theorem good153 : Good row153.ts := close _ _ valid153 orbit153 (And.intro good263 (And.intro good246 (And.intro good246 (And.intro good269 (And.intro good272 (And.intro good272 (And.intro good274 (True.intro))))))))
def edges154 : List Edge := [⟨13,⟨1,4,8,2,16,32,64⟩,row228.ts⟩,⟨25,⟨1,2,4,8,16,32,64⟩,row264.ts⟩,⟨37,⟨4,1,32,2,16,8,64⟩,row258.ts⟩,⟨38,⟨2,4,1,32,8,16,64⟩,row272.ts⟩,⟨41,⟨32,8,1,4,64,2,16⟩,row271.ts⟩,⟨69,⟨4,1,64,2,16,8,32⟩,row258.ts⟩,⟨70,⟨2,4,1,64,8,16,32⟩,row272.ts⟩,⟨73,⟨64,8,1,4,32,2,16⟩,row271.ts⟩]
theorem orbit154 : orbit row154.ts edges154 = true := by decide +kernel
theorem good154 : Good row154.ts := close _ _ valid154 orbit154 (And.intro good228 (And.intro good264 (And.intro good258 (And.intro good272 (And.intro good271 (And.intro good258 (And.intro good272 (And.intro good271 (True.intro)))))))))
def edges155 : List Edge := [⟨21,⟨1,16,4,32,2,8,64⟩,row270.ts⟩,⟨22,⟨2,16,4,32,1,8,64⟩,row270.ts⟩,⟨25,⟨1,16,8,32,2,4,64⟩,row270.ts⟩,⟨26,⟨2,16,8,32,1,4,64⟩,row270.ts⟩,⟨37,⟨1,32,4,16,2,8,64⟩,row270.ts⟩,⟨38,⟨2,32,4,16,1,8,64⟩,row270.ts⟩,⟨41,⟨1,32,8,16,2,4,64⟩,row270.ts⟩,⟨42,⟨2,32,8,16,1,4,64⟩,row270.ts⟩]
theorem orbit155 : orbit row155.ts edges155 = true := by decide +kernel
theorem good155 : Good row155.ts := close _ _ valid155 orbit155 (And.intro good270 (And.intro good270 (And.intro good270 (And.intro good270 (And.intro good270 (And.intro good270 (And.intro good270 (And.intro good270 (True.intro)))))))))
def edges156 : List Edge := [⟨14,⟨2,4,8,1,32,64,16⟩,row274.ts⟩,⟨22,⟨2,4,16,1,64,32,8⟩,row274.ts⟩,⟨26,⟨2,8,16,32,64,1,4⟩,row274.ts⟩,⟨28,⟨4,8,16,64,32,1,2⟩,row274.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row603.ts⟩]
theorem orbit156 : orbit row156.ts edges156 = true := by decide +kernel
theorem good156 : Good row156.ts := close _ _ valid156 orbit156 (And.intro good274 (And.intro good274 (And.intro good274 (And.intro good274 (And.intro good603 (True.intro))))))
def edges31 : List Edge := [⟨21,⟨1,2,4,8,16,32,64⟩,row74.ts⟩,⟨22,⟨2,1,4,8,16,32,64⟩,row74.ts⟩,⟨25,⟨1,2,8,4,16,32,64⟩,row74.ts⟩,⟨26,⟨2,1,8,4,16,32,64⟩,row74.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row75.ts⟩,⟨35,⟨1,2,4,8,16,32,64⟩,row76.ts⟩,⟨37,⟨1,2,4,8,16,32,64⟩,row77.ts⟩,⟨38,⟨2,1,4,8,16,32,64⟩,row77.ts⟩,⟨41,⟨1,2,8,4,16,32,64⟩,row77.ts⟩,⟨42,⟨2,1,8,4,16,32,64⟩,row77.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row76.ts⟩,⟨69,⟨1,2,4,8,16,64,32⟩,row77.ts⟩,⟨70,⟨2,1,4,8,16,64,32⟩,row77.ts⟩,⟨73,⟨1,2,8,4,16,64,32⟩,row77.ts⟩,⟨74,⟨2,1,8,4,16,64,32⟩,row77.ts⟩]
theorem orbit31 : orbit row31.ts edges31 = true := by decide +kernel
theorem good31 : Good row31.ts := close _ _ valid31 orbit31 (And.intro good74 (And.intro good74 (And.intro good74 (And.intro good74 (And.intro good75 (And.intro good76 (And.intro good77 (And.intro good77 (And.intro good77 (And.intro good77 (And.intro good76 (And.intro good77 (And.intro good77 (And.intro good77 (And.intro good77 (True.intro))))))))))))))))
def edges32 : List Edge := [⟨14,⟨1,2,4,8,16,32,64⟩,row74.ts⟩,⟨22,⟨1,2,4,16,8,32,64⟩,row74.ts⟩,⟨25,⟨1,2,4,8,16,32,64⟩,row78.ts⟩,⟨26,⟨1,2,4,8,16,32,64⟩,row79.ts⟩,⟨28,⟨1,4,2,8,16,32,64⟩,row79.ts⟩,⟨35,⟨1,2,4,8,16,32,64⟩,row80.ts⟩,⟨37,⟨1,4,2,8,16,32,64⟩,row80.ts⟩,⟨38,⟨1,2,4,8,16,32,64⟩,row81.ts⟩,⟨41,⟨1,2,4,8,16,32,64⟩,row82.ts⟩,⟨49,⟨1,2,4,16,8,32,64⟩,row82.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row80.ts⟩,⟨69,⟨1,4,2,8,16,64,32⟩,row80.ts⟩,⟨70,⟨1,2,4,8,16,64,32⟩,row81.ts⟩,⟨73,⟨1,2,4,8,16,64,32⟩,row82.ts⟩,⟨81,⟨1,2,4,16,8,64,32⟩,row82.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row83.ts⟩]
theorem orbit32 : orbit row32.ts edges32 = true := by decide +kernel
theorem good32 : Good row32.ts := close _ _ valid32 orbit32 (And.intro good74 (And.intro good74 (And.intro good78 (And.intro good79 (And.intro good79 (And.intro good80 (And.intro good80 (And.intro good81 (And.intro good82 (And.intro good82 (And.intro good80 (And.intro good80 (And.intro good81 (And.intro good82 (And.intro good82 (And.intro good83 (True.intro)))))))))))))))))
def edges33 : List Edge := [⟨14,⟨2,1,4,8,16,32,64⟩,row74.ts⟩,⟨21,⟨1,2,4,16,8,32,64⟩,row74.ts⟩,⟨25,⟨1,2,8,4,16,32,64⟩,row79.ts⟩,⟨26,⟨2,1,16,4,8,32,64⟩,row79.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row84.ts⟩,⟨35,⟨1,2,4,8,16,32,64⟩,row85.ts⟩,⟨37,⟨1,2,4,8,16,32,64⟩,row86.ts⟩,⟨38,⟨2,1,4,16,8,32,64⟩,row86.ts⟩,⟨42,⟨1,2,4,8,16,32,64⟩,row87.ts⟩,⟨49,⟨2,1,4,16,8,32,64⟩,row87.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row85.ts⟩,⟨69,⟨1,2,4,8,16,64,32⟩,row86.ts⟩,⟨70,⟨2,1,4,16,8,64,32⟩,row86.ts⟩,⟨74,⟨1,2,4,8,16,64,32⟩,row87.ts⟩,⟨81,⟨2,1,4,16,8,64,32⟩,row87.ts⟩]
theorem orbit33 : orbit row33.ts edges33 = true := by decide +kernel
theorem good33 : Good row33.ts := close _ _ valid33 orbit33 (And.intro good74 (And.intro good74 (And.intro good79 (And.intro good79 (And.intro good84 (And.intro good85 (And.intro good86 (And.intro good86 (And.intro good87 (And.intro good87 (And.intro good85 (And.intro good86 (And.intro good86 (And.intro good87 (And.intro good87 (True.intro))))))))))))))))
def edges34 : List Edge := [⟨14,⟨1,2,4,8,16,32,64⟩,row75.ts⟩,⟨21,⟨1,4,2,8,16,32,64⟩,row79.ts⟩,⟨22,⟨1,2,4,8,16,32,64⟩,row84.ts⟩,⟨25,⟨1,8,2,4,16,32,64⟩,row79.ts⟩,⟨26,⟨1,2,8,4,16,32,64⟩,row84.ts⟩,⟨37,⟨1,2,4,8,16,32,64⟩,row88.ts⟩,⟨38,⟨1,2,4,8,16,32,64⟩,row89.ts⟩,⟨41,⟨1,2,8,4,16,32,64⟩,row88.ts⟩,⟨42,⟨1,2,8,4,16,32,64⟩,row89.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row90.ts⟩,⟨69,⟨1,2,4,8,16,64,32⟩,row88.ts⟩,⟨70,⟨1,2,4,8,16,64,32⟩,row89.ts⟩,⟨73,⟨1,2,8,4,16,64,32⟩,row88.ts⟩,⟨74,⟨1,2,8,4,16,64,32⟩,row89.ts⟩,⟨81,⟨1,2,4,8,16,64,32⟩,row90.ts⟩]
theorem orbit34 : orbit row34.ts edges34 = true := by decide +kernel
theorem good34 : Good row34.ts := close _ _ valid34 orbit34 (And.intro good75 (And.intro good79 (And.intro good84 (And.intro good79 (And.intro good84 (And.intro good88 (And.intro good89 (And.intro good88 (And.intro good89 (And.intro good90 (And.intro good88 (And.intro good89 (And.intro good88 (And.intro good89 (And.intro good90 (True.intro))))))))))))))))
def edges35 : List Edge := [⟨14,⟨1,2,4,8,16,32,64⟩,row76.ts⟩,⟨21,⟨1,2,4,8,16,32,64⟩,row80.ts⟩,⟨22,⟨1,2,4,8,16,32,64⟩,row85.ts⟩,⟨25,⟨1,2,8,4,16,32,64⟩,row80.ts⟩,⟨26,⟨1,2,8,4,16,32,64⟩,row85.ts⟩,⟨37,⟨1,2,4,8,32,16,64⟩,row80.ts⟩,⟨38,⟨1,2,4,8,32,16,64⟩,row85.ts⟩,⟨41,⟨1,2,8,4,32,16,64⟩,row80.ts⟩,⟨42,⟨1,2,8,4,32,16,64⟩,row85.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row91.ts⟩,⟨67,⟨1,2,4,8,16,32,64⟩,row92.ts⟩,⟨69,⟨1,2,4,8,16,32,64⟩,row93.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row94.ts⟩,⟨73,⟨1,2,8,4,16,32,64⟩,row93.ts⟩,⟨74,⟨1,2,8,4,16,32,64⟩,row94.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row95.ts⟩,⟨97,⟨1,2,4,8,32,16,64⟩,row95.ts⟩]
theorem orbit35 : orbit row35.ts edges35 = true := by decide +kernel
theorem good35 : Good row35.ts := close _ _ valid35 orbit35 (And.intro good76 (And.intro good80 (And.intro good85 (And.intro good80 (And.intro good85 (And.intro good80 (And.intro good85 (And.intro good80 (And.intro good85 (And.intro good91 (And.intro good92 (And.intro good93 (And.intro good94 (And.intro good93 (And.intro good94 (And.intro good95 (And.intro good95 (True.intro))))))))))))))))))
def edges36 : List Edge := [⟨14,⟨1,2,4,8,16,32,64⟩,row77.ts⟩,⟨21,⟨1,4,2,8,16,32,64⟩,row80.ts⟩,⟨22,⟨1,2,4,8,16,32,64⟩,row86.ts⟩,⟨25,⟨1,2,8,4,16,32,64⟩,row82.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row88.ts⟩,⟨35,⟨1,2,4,8,32,16,64⟩,row80.ts⟩,⟨38,⟨1,4,2,8,32,16,64⟩,row86.ts⟩,⟨41,⟨1,4,8,2,32,16,64⟩,row82.ts⟩,⟨42,⟨1,4,2,8,32,16,64⟩,row88.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row96.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row93.ts⟩,⟨69,⟨1,4,2,8,32,64,16⟩,row93.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row97.ts⟩,⟨73,⟨1,2,4,8,16,32,64⟩,row98.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row99.ts⟩,⟨97,⟨1,4,2,8,32,16,64⟩,row99.ts⟩]
theorem orbit36 : orbit row36.ts edges36 = true := by decide +kernel
theorem good36 : Good row36.ts := close _ _ valid36 orbit36 (And.intro good77 (And.intro good80 (And.intro good86 (And.intro good82 (And.intro good88 (And.intro good80 (And.intro good86 (And.intro good82 (And.intro good88 (And.intro good96 (And.intro good93 (And.intro good93 (And.intro good97 (And.intro good98 (And.intro good99 (And.intro good99 (True.intro)))))))))))))))))
def edges37 : List Edge := [⟨14,⟨2,1,4,8,16,32,64⟩,row77.ts⟩,⟨21,⟨1,2,4,8,16,32,64⟩,row81.ts⟩,⟨22,⟨2,1,4,16,8,32,64⟩,row86.ts⟩,⟨26,⟨1,2,8,4,16,32,64⟩,row87.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row89.ts⟩,⟨35,⟨1,2,4,8,32,16,64⟩,row85.ts⟩,⟨37,⟨1,4,2,8,32,16,64⟩,row86.ts⟩,⟨41,⟨1,8,2,4,32,16,64⟩,row88.ts⟩,⟨42,⟨1,2,4,8,16,32,64⟩,row100.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row101.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row94.ts⟩,⟨69,⟨1,2,4,8,16,64,32⟩,row97.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row102.ts⟩,⟨74,⟨1,2,4,8,16,32,64⟩,row103.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row104.ts⟩]
theorem orbit37 : orbit row37.ts edges37 = true := by decide +kernel
theorem good37 : Good row37.ts := close _ _ valid37 orbit37 (And.intro good77 (And.intro good81 (And.intro good86 (And.intro good87 (And.intro good89 (And.intro good85 (And.intro good86 (And.intro good88 (And.intro good100 (And.intro good101 (And.intro good94 (And.intro good97 (And.intro good102 (And.intro good103 (And.intro good104 (True.intro))))))))))))))))
def edges38 : List Edge := [⟨21,⟨1,2,4,16,8,32,64⟩,row82.ts⟩,⟨22,⟨2,1,4,16,8,32,64⟩,row87.ts⟩,⟨25,⟨1,2,8,16,4,32,64⟩,row82.ts⟩,⟨26,⟨2,1,8,16,4,32,64⟩,row87.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row90.ts⟩,⟨35,⟨1,2,4,8,16,32,64⟩,row91.ts⟩,⟨37,⟨1,2,4,8,16,32,64⟩,row96.ts⟩,⟨38,⟨1,2,4,8,16,32,64⟩,row101.ts⟩,⟨41,⟨1,2,8,4,16,32,64⟩,row96.ts⟩,⟨42,⟨1,2,8,4,16,32,64⟩,row101.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row95.ts⟩,⟨69,⟨1,2,4,8,16,64,32⟩,row99.ts⟩,⟨73,⟨1,2,8,4,16,64,32⟩,row99.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row105.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row106.ts⟩]
theorem orbit38 : orbit row38.ts edges38 = true := by decide +kernel
theorem good38 : Good row38.ts := close _ _ valid38 orbit38 (And.intro good82 (And.intro good87 (And.intro good82 (And.intro good87 (And.intro good90 (And.intro good91 (And.intro good96 (And.intro good101 (And.intro good96 (And.intro good101 (And.intro good95 (And.intro good99 (And.intro good99 (And.intro good105 (And.intro good106 (True.intro))))))))))))))))
def edges39 : List Edge := [⟨21,⟨1,2,4,8,16,32,64⟩,row83.ts⟩,⟨25,⟨1,2,8,4,16,32,64⟩,row83.ts⟩,⟨35,⟨1,2,4,8,32,16,64⟩,row95.ts⟩,⟨37,⟨1,4,2,8,32,16,64⟩,row99.ts⟩,⟨38,⟨1,2,4,8,16,32,64⟩,row104.ts⟩,⟨41,⟨1,8,2,4,32,16,64⟩,row99.ts⟩,⟨42,⟨1,2,8,4,16,32,64⟩,row104.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row106.ts⟩,⟨67,⟨1,2,4,8,64,16,32⟩,row95.ts⟩,⟨69,⟨1,4,2,8,64,16,32⟩,row99.ts⟩,⟨70,⟨1,2,4,8,16,64,32⟩,row104.ts⟩,⟨73,⟨1,8,2,4,64,16,32⟩,row99.ts⟩,⟨74,⟨1,2,8,4,16,64,32⟩,row104.ts⟩,⟨81,⟨1,2,4,8,16,64,32⟩,row106.ts⟩]
theorem orbit39 : orbit row39.ts edges39 = true := by decide +kernel
theorem good39 : Good row39.ts := close _ _ valid39 orbit39 (And.intro good83 (And.intro good83 (And.intro good95 (And.intro good99 (And.intro good104 (And.intro good99 (And.intro good104 (And.intro good106 (And.intro good95 (And.intro good99 (And.intro good104 (And.intro good99 (And.intro good104 (And.intro good106 (True.intro)))))))))))))))
def edges40 : List Edge := [⟨14,⟨2,4,8,1,16,32,64⟩,row74.ts⟩,⟨19,⟨2,1,16,4,8,32,64⟩,row79.ts⟩,⟨21,⟨1,4,2,8,16,32,64⟩,row84.ts⟩,⟨25,⟨1,8,2,4,16,32,64⟩,row84.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row107.ts⟩,⟨35,⟨1,2,4,8,32,16,64⟩,row100.ts⟩,⟨38,⟨1,2,4,8,16,32,64⟩,row108.ts⟩,⟨42,⟨1,2,8,4,16,32,64⟩,row108.ts⟩,⟨44,⟨1,2,4,8,16,32,64⟩,row109.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row110.ts⟩,⟨67,⟨1,2,4,8,64,16,32⟩,row100.ts⟩,⟨70,⟨1,2,4,8,16,64,32⟩,row108.ts⟩,⟨74,⟨1,2,8,4,16,64,32⟩,row108.ts⟩,⟨76,⟨1,2,4,8,16,64,32⟩,row109.ts⟩,⟨81,⟨1,2,4,8,16,64,32⟩,row110.ts⟩]
theorem orbit40 : orbit row40.ts edges40 = true := by decide +kernel
theorem good40 : Good row40.ts := close _ _ valid40 orbit40 (And.intro good74 (And.intro good79 (And.intro good84 (And.intro good84 (And.intro good107 (And.intro good100 (And.intro good108 (And.intro good108 (And.intro good109 (And.intro good110 (And.intro good100 (And.intro good108 (And.intro good108 (And.intro good109 (And.intro good110 (True.intro))))))))))))))))
def edges41 : List Edge := [⟨14,⟨2,4,1,8,16,32,64⟩,row76.ts⟩,⟨19,⟨2,1,4,16,8,32,64⟩,row86.ts⟩,⟨21,⟨4,1,2,16,8,32,64⟩,row86.ts⟩,⟨26,⟨1,2,4,8,16,32,64⟩,row108.ts⟩,⟨28,⟨1,4,2,8,16,32,64⟩,row108.ts⟩,⟨35,⟨2,1,4,32,8,16,64⟩,row86.ts⟩,⟨37,⟨4,1,2,32,8,16,64⟩,row86.ts⟩,⟨42,⟨1,2,4,8,32,16,64⟩,row108.ts⟩,⟨44,⟨1,4,2,8,32,16,64⟩,row108.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row111.ts⟩,⟨67,⟨1,2,4,8,64,16,32⟩,row102.ts⟩,⟨69,⟨1,4,2,8,64,16,32⟩,row102.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row112.ts⟩,⟨74,⟨1,2,4,8,16,32,64⟩,row113.ts⟩,⟨76,⟨1,4,2,8,16,32,64⟩,row113.ts⟩]
theorem orbit41 : orbit row41.ts edges41 = true := by decide +kernel
theorem good41 : Good row41.ts := close _ _ valid41 orbit41 (And.intro good76 (And.intro good86 (And.intro good86 (And.intro good108 (And.intro good108 (And.intro good86 (And.intro good86 (And.intro good108 (And.intro good108 (And.intro good111 (And.intro good102 (And.intro good102 (And.intro good112 (And.intro good113 (And.intro good113 (True.intro))))))))))))))))
def edges42 : List Edge := [⟨14,⟨2,4,8,1,16,32,64⟩,row77.ts⟩,⟨19,⟨1,2,4,8,16,32,64⟩,row87.ts⟩,⟨25,⟨1,8,2,4,16,32,64⟩,row89.ts⟩,⟨26,⟨1,2,8,4,16,32,64⟩,row108.ts⟩,⟨28,⟨1,4,2,8,16,32,64⟩,row109.ts⟩,⟨35,⟨1,2,8,4,32,16,64⟩,row87.ts⟩,⟨37,⟨1,4,2,8,32,16,64⟩,row89.ts⟩,⟨38,⟨1,2,4,8,32,16,64⟩,row108.ts⟩,⟨44,⟨1,8,2,4,32,16,64⟩,row109.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row114.ts⟩,⟨67,⟨1,2,4,8,64,16,32⟩,row103.ts⟩,⟨70,⟨1,2,4,8,16,64,32⟩,row113.ts⟩,⟨74,⟨1,2,8,4,32,64,16⟩,row113.ts⟩,⟨76,⟨1,2,4,8,16,32,64⟩,row115.ts⟩]
theorem orbit42 : orbit row42.ts edges42 = true := by decide +kernel
theorem good42 : Good row42.ts := close _ _ valid42 orbit42 (And.intro good77 (And.intro good87 (And.intro good89 (And.intro good108 (And.intro good109 (And.intro good87 (And.intro good89 (And.intro good108 (And.intro good109 (And.intro good114 (And.intro good103 (And.intro good113 (And.intro good113 (And.intro good115 (True.intro)))))))))))))))
def edges43 : List Edge := [⟨19,⟨2,1,4,16,8,32,64⟩,row87.ts⟩,⟨21,⟨4,1,2,16,8,32,64⟩,row87.ts⟩,⟨25,⟨1,8,2,4,16,32,64⟩,row90.ts⟩,⟨26,⟨1,2,4,8,16,32,64⟩,row110.ts⟩,⟨28,⟨1,4,2,8,16,32,64⟩,row110.ts⟩,⟨35,⟨1,2,4,8,32,16,64⟩,row101.ts⟩,⟨37,⟨1,4,2,8,32,16,64⟩,row101.ts⟩,⟨38,⟨1,2,4,8,16,32,64⟩,row111.ts⟩,⟨42,⟨1,2,4,8,16,32,64⟩,row114.ts⟩,⟨44,⟨1,4,2,8,16,32,64⟩,row114.ts⟩,⟨67,⟨1,2,4,8,64,16,32⟩,row104.ts⟩,⟨69,⟨1,4,2,8,64,16,32⟩,row104.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row116.ts⟩]
theorem orbit43 : orbit row43.ts edges43 = true := by decide +kernel
theorem good43 : Good row43.ts := close _ _ valid43 orbit43 (And.intro good87 (And.intro good87 (And.intro good90 (And.intro good110 (And.intro good110 (And.intro good101 (And.intro good101 (And.intro good111 (And.intro good114 (And.intro good114 (And.intro good104 (And.intro good104 (And.intro good116 (True.intro))))))))))))))
def edges44 : List Edge := [⟨19,⟨1,2,4,8,16,32,64⟩,row105.ts⟩,⟨21,⟨1,4,2,8,16,32,64⟩,row105.ts⟩,⟨22,⟨1,2,4,8,16,32,64⟩,row116.ts⟩,⟨25,⟨1,8,2,4,16,32,64⟩,row105.ts⟩,⟨26,⟨1,2,8,4,16,32,64⟩,row116.ts⟩,⟨28,⟨1,4,8,2,16,32,64⟩,row116.ts⟩,⟨35,⟨1,2,4,8,32,16,64⟩,row106.ts⟩,⟨37,⟨1,4,2,8,32,16,64⟩,row106.ts⟩,⟨41,⟨1,8,2,4,32,16,64⟩,row106.ts⟩,⟨67,⟨1,2,4,8,64,16,32⟩,row106.ts⟩,⟨69,⟨1,4,2,8,64,16,32⟩,row106.ts⟩,⟨73,⟨1,8,2,4,64,16,32⟩,row106.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row117.ts⟩]
theorem orbit44 : orbit row44.ts edges44 = true := by decide +kernel
theorem good44 : Good row44.ts := close _ _ valid44 orbit44 (And.intro good105 (And.intro good105 (And.intro good116 (And.intro good105 (And.intro good116 (And.intro good116 (And.intro good106 (And.intro good106 (And.intro good106 (And.intro good106 (And.intro good106 (And.intro good106 (And.intro good117 (True.intro))))))))))))))
def edges45 : List Edge := [⟨13,⟨1,2,4,8,16,32,64⟩,row88.ts⟩,⟨14,⟨2,1,4,8,16,32,64⟩,row89.ts⟩,⟨21,⟨1,2,4,16,8,32,64⟩,row88.ts⟩,⟨22,⟨2,1,4,16,8,32,64⟩,row89.ts⟩,⟨25,⟨1,2,8,16,4,32,64⟩,row90.ts⟩,⟨38,⟨4,1,2,32,8,16,64⟩,row111.ts⟩,⟨41,⟨1,2,4,8,16,32,64⟩,row118.ts⟩,⟨42,⟨1,2,4,8,16,32,64⟩,row119.ts⟩,⟨49,⟨1,2,4,16,8,32,64⟩,row118.ts⟩,⟨50,⟨1,2,4,16,8,32,64⟩,row119.ts⟩,⟨69,⟨1,2,4,8,16,32,64⟩,row120.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row121.ts⟩,⟨73,⟨1,2,4,8,16,32,64⟩,row122.ts⟩,⟨81,⟨1,2,4,16,8,32,64⟩,row122.ts⟩]
theorem orbit45 : orbit row45.ts edges45 = true := by decide +kernel
theorem good45 : Good row45.ts := close _ _ valid45 orbit45 (And.intro good88 (And.intro good89 (And.intro good88 (And.intro good89 (And.intro good90 (And.intro good111 (And.intro good118 (And.intro good119 (And.intro good118 (And.intro good119 (And.intro good120 (And.intro good121 (And.intro good122 (And.intro good122 (True.intro)))))))))))))))
def edges46 : List Edge := [⟨13,⟨1,2,4,8,16,32,64⟩,row92.ts⟩,⟨14,⟨2,1,4,8,16,32,64⟩,row92.ts⟩,⟨21,⟨1,2,4,16,8,32,64⟩,row92.ts⟩,⟨22,⟨2,1,4,16,8,32,64⟩,row92.ts⟩,⟨25,⟨1,2,8,16,4,32,64⟩,row92.ts⟩,⟨26,⟨2,1,8,16,4,32,64⟩,row92.ts⟩,⟨37,⟨1,2,4,32,8,16,64⟩,row92.ts⟩,⟨38,⟨2,1,4,32,8,16,64⟩,row92.ts⟩,⟨41,⟨1,2,8,32,4,16,64⟩,row92.ts⟩,⟨42,⟨2,1,8,32,4,16,64⟩,row92.ts⟩,⟨49,⟨1,2,16,32,4,8,64⟩,row92.ts⟩,⟨50,⟨2,1,16,32,4,8,64⟩,row92.ts⟩,⟨69,⟨1,2,4,64,8,16,32⟩,row92.ts⟩,⟨70,⟨2,1,4,64,8,16,32⟩,row92.ts⟩,⟨73,⟨1,2,8,64,4,16,32⟩,row92.ts⟩,⟨74,⟨2,1,8,64,4,16,32⟩,row92.ts⟩,⟨81,⟨1,2,16,64,4,8,32⟩,row92.ts⟩,⟨82,⟨2,1,16,64,4,8,32⟩,row92.ts⟩,⟨97,⟨1,2,32,64,4,8,16⟩,row92.ts⟩,⟨98,⟨2,1,32,64,4,8,16⟩,row92.ts⟩]
theorem orbit46 : orbit row46.ts edges46 = true := by decide +kernel
theorem good46 : Good row46.ts := close _ _ valid46 orbit46 (And.intro good92 (And.intro good92 (And.intro good92 (And.intro good92 (And.intro good92 (And.intro good92 (And.intro good92 (And.intro good92 (And.intro good92 (And.intro good92 (And.intro good92 (And.intro good92 (And.intro good92 (And.intro good92 (And.intro good92 (And.intro good92 (And.intro good92 (And.intro good92 (And.intro good92 (And.intro good92 (True.intro)))))))))))))))))))))
def edges47 : List Edge := [⟨13,⟨1,2,4,8,16,32,64⟩,row93.ts⟩,⟨14,⟨2,1,4,8,16,32,64⟩,row94.ts⟩,⟨21,⟨1,2,4,16,8,32,64⟩,row93.ts⟩,⟨22,⟨2,1,4,16,8,32,64⟩,row94.ts⟩,⟨25,⟨1,2,8,16,4,32,64⟩,row95.ts⟩,⟨37,⟨1,2,4,32,8,16,64⟩,row93.ts⟩,⟨38,⟨2,1,4,32,8,16,64⟩,row94.ts⟩,⟨41,⟨1,2,8,32,4,16,64⟩,row95.ts⟩,⟨49,⟨1,2,16,32,4,8,64⟩,row95.ts⟩,⟨67,⟨1,2,4,64,8,16,32⟩,row92.ts⟩,⟨70,⟨4,1,2,64,8,16,32⟩,row112.ts⟩,⟨73,⟨1,2,4,8,16,32,64⟩,row123.ts⟩,⟨74,⟨1,2,4,8,16,32,64⟩,row124.ts⟩,⟨81,⟨1,2,4,16,8,32,64⟩,row123.ts⟩,⟨82,⟨1,2,4,16,8,32,64⟩,row124.ts⟩,⟨97,⟨1,2,4,32,8,16,64⟩,row123.ts⟩,⟨98,⟨1,2,4,32,8,16,64⟩,row124.ts⟩]
theorem orbit47 : orbit row47.ts edges47 = true := by decide +kernel
theorem good47 : Good row47.ts := close _ _ valid47 orbit47 (And.intro good93 (And.intro good94 (And.intro good93 (And.intro good94 (And.intro good95 (And.intro good93 (And.intro good94 (And.intro good95 (And.intro good95 (And.intro good92 (And.intro good112 (And.intro good123 (And.intro good124 (And.intro good123 (And.intro good124 (And.intro good123 (And.intro good124 (True.intro))))))))))))))))))
def edges48 : List Edge := [⟨13,⟨1,4,8,2,32,16,64⟩,row82.ts⟩,⟨14,⟨2,1,4,8,16,32,64⟩,row100.ts⟩,⟨21,⟨1,2,4,16,8,32,64⟩,row96.ts⟩,⟨25,⟨1,2,8,16,4,32,64⟩,row96.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row118.ts⟩,⟨35,⟨1,2,32,4,8,16,64⟩,row80.ts⟩,⟨38,⟨4,1,2,32,8,16,64⟩,row108.ts⟩,⟨42,⟨8,1,2,32,4,16,64⟩,row108.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row125.ts⟩,⟨50,⟨1,2,4,8,16,32,64⟩,row126.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row123.ts⟩,⟨69,⟨1,2,4,8,16,32,64⟩,row127.ts⟩,⟨73,⟨1,2,8,4,16,32,64⟩,row127.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row128.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row129.ts⟩,⟨98,⟨1,2,4,8,16,32,64⟩,row130.ts⟩]
theorem orbit48 : orbit row48.ts edges48 = true := by decide +kernel
theorem good48 : Good row48.ts := close _ _ valid48 orbit48 (And.intro good82 (And.intro good100 (And.intro good96 (And.intro good96 (And.intro good118 (And.intro good80 (And.intro good108 (And.intro good108 (And.intro good125 (And.intro good126 (And.intro good123 (And.intro good127 (And.intro good127 (And.intro good128 (And.intro good129 (And.intro good130 (True.intro)))))))))))))))))
def edges49 : List Edge := [⟨13,⟨1,4,2,8,32,16,64⟩,row88.ts⟩,⟨14,⟨2,8,1,4,32,16,64⟩,row88.ts⟩,⟨22,⟨2,1,4,16,8,32,64⟩,row101.ts⟩,⟨25,⟨1,2,8,16,4,32,64⟩,row101.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row119.ts⟩,⟨35,⟨1,2,32,4,8,16,64⟩,row85.ts⟩,⟨38,⟨4,2,1,32,8,16,64⟩,row108.ts⟩,⟨41,⟨8,1,2,32,4,16,64⟩,row108.ts⟩,⟨49,⟨1,2,4,16,8,32,64⟩,row126.ts⟩,⟨50,⟨2,1,8,16,4,32,64⟩,row126.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row124.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row131.ts⟩,⟨73,⟨2,1,8,4,16,32,64⟩,row131.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row132.ts⟩,⟨98,⟨2,1,8,4,16,32,64⟩,row132.ts⟩]
theorem orbit49 : orbit row49.ts edges49 = true := by decide +kernel
theorem good49 : Good row49.ts := close _ _ valid49 orbit49 (And.intro good88 (And.intro good88 (And.intro good101 (And.intro good101 (And.intro good119 (And.intro good85 (And.intro good108 (And.intro good108 (And.intro good126 (And.intro good126 (And.intro good124 (And.intro good131 (And.intro good131 (And.intro good132 (And.intro good132 (True.intro))))))))))))))))
def edges50 : List Edge := [⟨13,⟨1,4,2,8,32,64,16⟩,row93.ts⟩,⟨14,⟨2,1,4,8,16,32,64⟩,row102.ts⟩,⟨21,⟨1,4,2,16,32,64,8⟩,row93.ts⟩,⟨22,⟨2,1,4,16,8,32,64⟩,row102.ts⟩,⟨25,⟨1,2,8,16,4,32,64⟩,row105.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row120.ts⟩,⟨35,⟨1,2,4,32,8,16,64⟩,row93.ts⟩,⟨38,⟨4,1,2,32,64,8,16⟩,row102.ts⟩,⟨41,⟨1,2,4,8,16,32,64⟩,row127.ts⟩,⟨49,⟨1,2,4,16,8,32,64⟩,row127.ts⟩,⟨67,⟨1,2,4,64,8,16,32⟩,row93.ts⟩,⟨70,⟨4,1,2,64,32,8,16⟩,row102.ts⟩,⟨73,⟨1,2,4,8,16,64,32⟩,row127.ts⟩,⟨81,⟨1,2,4,16,8,64,32⟩,row127.ts⟩,⟨97,⟨1,4,32,64,2,8,16⟩,row105.ts⟩,⟨98,⟨1,4,2,32,64,8,16⟩,row120.ts⟩]
theorem orbit50 : orbit row50.ts edges50 = true := by decide +kernel
theorem good50 : Good row50.ts := close _ _ valid50 orbit50 (And.intro good93 (And.intro good102 (And.intro good93 (And.intro good102 (And.intro good105 (And.intro good120 (And.intro good93 (And.intro good102 (And.intro good127 (And.intro good127 (And.intro good93 (And.intro good102 (And.intro good127 (And.intro good127 (And.intro good105 (And.intro good120 (True.intro)))))))))))))))))
def edges51 : List Edge := [⟨13,⟨1,2,4,8,16,32,64⟩,row97.ts⟩,⟨14,⟨2,1,4,8,16,64,32⟩,row97.ts⟩,⟨21,⟨1,2,4,16,8,32,64⟩,row97.ts⟩,⟨22,⟨2,1,4,16,8,64,32⟩,row97.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row121.ts⟩,⟨35,⟨1,2,4,32,8,16,64⟩,row94.ts⟩,⟨38,⟨4,2,1,32,64,8,16⟩,row102.ts⟩,⟨42,⟨1,2,4,8,16,32,64⟩,row131.ts⟩,⟨50,⟨1,2,4,16,8,32,64⟩,row131.ts⟩,⟨67,⟨2,1,4,64,8,16,32⟩,row94.ts⟩,⟨69,⟨4,1,2,64,32,8,16⟩,row102.ts⟩,⟨73,⟨2,1,4,8,16,64,32⟩,row131.ts⟩,⟨81,⟨2,1,4,16,8,64,32⟩,row131.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row133.ts⟩,⟨98,⟨2,1,4,8,16,64,32⟩,row133.ts⟩]
theorem orbit51 : orbit row51.ts edges51 = true := by decide +kernel
theorem good51 : Good row51.ts := close _ _ valid51 orbit51 (And.intro good97 (And.intro good97 (And.intro good97 (And.intro good97 (And.intro good121 (And.intro good94 (And.intro good102 (And.intro good131 (And.intro good131 (And.intro good94 (And.intro good102 (And.intro good131 (And.intro good131 (And.intro good133 (And.intro good133 (True.intro))))))))))))))))
def edges52 : List Edge := [⟨13,⟨1,2,4,8,16,32,64⟩,row98.ts⟩,⟨14,⟨2,1,4,8,16,32,64⟩,row103.ts⟩,⟨21,⟨1,2,4,16,8,32,64⟩,row99.ts⟩,⟨25,⟨1,2,8,16,4,64,32⟩,row99.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row122.ts⟩,⟨35,⟨1,2,4,32,8,16,64⟩,row95.ts⟩,⟨41,⟨1,2,8,4,16,32,64⟩,row127.ts⟩,⟨42,⟨2,1,8,4,16,32,64⟩,row131.ts⟩,⟨49,⟨1,2,4,16,8,32,64⟩,row128.ts⟩,⟨67,⟨1,2,8,64,4,16,32⟩,row95.ts⟩,⟨69,⟨1,2,4,8,16,64,32⟩,row127.ts⟩,⟨70,⟨2,1,4,8,16,64,32⟩,row131.ts⟩,⟨81,⟨1,2,8,16,4,64,32⟩,row128.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row134.ts⟩,⟨98,⟨1,2,4,8,16,32,64⟩,row135.ts⟩]
theorem orbit52 : orbit row52.ts edges52 = true := by decide +kernel
theorem good52 : Good row52.ts := close _ _ valid52 orbit52 (And.intro good98 (And.intro good103 (And.intro good99 (And.intro good99 (And.intro good122 (And.intro good95 (And.intro good127 (And.intro good131 (And.intro good128 (And.intro good95 (And.intro good127 (And.intro good131 (And.intro good128 (And.intro good134 (And.intro good135 (True.intro))))))))))))))))
def edges53 : List Edge := [⟨13,⟨1,4,2,8,32,16,64⟩,row99.ts⟩,⟨21,⟨1,4,2,16,32,8,64⟩,row99.ts⟩,⟨25,⟨1,2,8,16,4,32,64⟩,row106.ts⟩,⟨35,⟨1,2,32,4,8,16,64⟩,row93.ts⟩,⟨38,⟨4,1,2,32,8,16,64⟩,row113.ts⟩,⟨41,⟨1,2,4,8,16,32,64⟩,row129.ts⟩,⟨42,⟨1,2,4,8,16,32,64⟩,row132.ts⟩,⟨49,⟨1,2,4,16,8,32,64⟩,row129.ts⟩,⟨50,⟨1,2,4,16,8,32,64⟩,row132.ts⟩,⟨67,⟨1,2,4,64,8,16,32⟩,row123.ts⟩,⟨69,⟨1,4,32,64,2,8,16⟩,row105.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row133.ts⟩,⟨73,⟨1,2,4,8,16,32,64⟩,row134.ts⟩,⟨81,⟨1,2,4,16,8,32,64⟩,row134.ts⟩,⟨98,⟨1,2,4,8,16,32,64⟩,row136.ts⟩]
theorem orbit53 : orbit row53.ts edges53 = true := by decide +kernel
theorem good53 : Good row53.ts := close _ _ valid53 orbit53 (And.intro good99 (And.intro good99 (And.intro good106 (And.intro good93 (And.intro good113 (And.intro good129 (And.intro good132 (And.intro good129 (And.intro good132 (And.intro good123 (And.intro good105 (And.intro good133 (And.intro good134 (And.intro good134 (And.intro good136 (True.intro))))))))))))))))
def edges54 : List Edge := [⟨14,⟨2,1,4,8,16,32,64⟩,row104.ts⟩,⟨22,⟨2,1,4,16,8,32,64⟩,row104.ts⟩,⟨35,⟨1,2,32,4,8,16,64⟩,row94.ts⟩,⟨38,⟨4,2,1,32,8,16,64⟩,row113.ts⟩,⟨41,⟨1,2,4,8,16,32,64⟩,row130.ts⟩,⟨42,⟨2,1,8,4,16,32,64⟩,row132.ts⟩,⟨49,⟨1,2,4,16,8,32,64⟩,row130.ts⟩,⟨50,⟨2,1,16,4,8,32,64⟩,row132.ts⟩,⟨67,⟨1,2,4,64,8,16,32⟩,row124.ts⟩,⟨69,⟨1,4,2,32,64,8,16⟩,row120.ts⟩,⟨70,⟨2,1,4,8,16,64,32⟩,row133.ts⟩,⟨73,⟨1,2,4,8,16,32,64⟩,row135.ts⟩,⟨81,⟨1,2,4,16,8,32,64⟩,row135.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row136.ts⟩]
theorem orbit54 : orbit row54.ts edges54 = true := by decide +kernel
theorem good54 : Good row54.ts := close _ _ valid54 orbit54 (And.intro good104 (And.intro good104 (And.intro good94 (And.intro good113 (And.intro good130 (And.intro good132 (And.intro good130 (And.intro good132 (And.intro good124 (And.intro good120 (And.intro good133 (And.intro good135 (And.intro good135 (And.intro good136 (True.intro)))))))))))))))
def edges55 : List Edge := [⟨35,⟨32,1,2,64,4,8,16⟩,row112.ts⟩,⟨37,⟨1,2,4,8,16,32,64⟩,row136.ts⟩,⟨38,⟨2,1,4,8,16,32,64⟩,row136.ts⟩,⟨41,⟨1,2,8,4,16,32,64⟩,row136.ts⟩,⟨42,⟨2,1,8,4,16,32,64⟩,row136.ts⟩,⟨49,⟨1,2,16,4,8,32,64⟩,row136.ts⟩,⟨50,⟨2,1,16,4,8,32,64⟩,row136.ts⟩,⟨67,⟨64,1,2,32,4,8,16⟩,row112.ts⟩,⟨69,⟨1,2,4,8,16,64,32⟩,row136.ts⟩,⟨70,⟨2,1,4,8,16,64,32⟩,row136.ts⟩,⟨73,⟨1,2,8,4,16,64,32⟩,row136.ts⟩,⟨74,⟨2,1,8,4,16,64,32⟩,row136.ts⟩,⟨81,⟨1,2,16,4,8,64,32⟩,row136.ts⟩,⟨82,⟨2,1,16,4,8,64,32⟩,row136.ts⟩]
theorem orbit55 : orbit row55.ts edges55 = true := by decide +kernel
theorem good55 : Good row55.ts := close _ _ valid55 orbit55 (And.intro good112 (And.intro good136 (And.intro good136 (And.intro good136 (And.intro good136 (And.intro good136 (And.intro good136 (And.intro good112 (And.intro good136 (And.intro good136 (And.intro good136 (And.intro good136 (And.intro good136 (And.intro good136 (True.intro)))))))))))))))
def edges56 : List Edge := [⟨13,⟨1,4,8,2,16,32,64⟩,row81.ts⟩,⟨14,⟨2,1,4,8,16,32,64⟩,row109.ts⟩,⟨22,⟨4,1,2,16,8,32,64⟩,row110.ts⟩,⟨26,⟨8,1,2,16,4,32,64⟩,row110.ts⟩,⟨28,⟨16,1,4,8,2,32,64⟩,row109.ts⟩,⟨35,⟨1,2,4,8,32,16,64⟩,row118.ts⟩,⟨37,⟨1,4,2,16,32,8,64⟩,row126.ts⟩,⟨41,⟨1,8,2,16,32,4,64⟩,row126.ts⟩,⟨49,⟨1,16,4,8,32,2,64⟩,row118.ts⟩,⟨50,⟨1,2,4,8,16,32,64⟩,row137.ts⟩,⟨69,⟨1,4,2,16,64,8,32⟩,row130.ts⟩,⟨73,⟨1,8,2,16,64,4,32⟩,row130.ts⟩,⟨76,⟨1,2,4,8,16,32,64⟩,row138.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row139.ts⟩]
theorem orbit56 : orbit row56.ts edges56 = true := by decide +kernel
theorem good56 : Good row56.ts := close _ _ valid56 orbit56 (And.intro good81 (And.intro good109 (And.intro good110 (And.intro good110 (And.intro good109 (And.intro good118 (And.intro good126 (And.intro good126 (And.intro good118 (And.intro good137 (And.intro good130 (And.intro good130 (And.intro good138 (And.intro good139 (True.intro)))))))))))))))
def edges57 : List Edge := [⟨13,⟨1,4,8,2,16,32,64⟩,row83.ts⟩,⟨19,⟨1,2,16,4,8,32,64⟩,row83.ts⟩,⟨35,⟨1,2,4,8,32,16,64⟩,row128.ts⟩,⟨37,⟨1,4,2,16,32,8,64⟩,row128.ts⟩,⟨41,⟨1,8,2,16,32,4,64⟩,row128.ts⟩,⟨44,⟨1,2,4,8,16,32,64⟩,row139.ts⟩,⟨49,⟨1,16,4,8,32,2,64⟩,row128.ts⟩,⟨50,⟨1,4,2,16,8,32,64⟩,row139.ts⟩,⟨67,⟨1,2,4,8,64,16,32⟩,row128.ts⟩,⟨69,⟨1,4,2,16,64,8,32⟩,row128.ts⟩,⟨73,⟨1,8,2,16,64,4,32⟩,row128.ts⟩,⟨76,⟨1,2,4,8,16,64,32⟩,row139.ts⟩,⟨81,⟨1,16,4,8,64,2,32⟩,row128.ts⟩,⟨82,⟨1,4,2,16,8,64,32⟩,row139.ts⟩]
theorem orbit57 : orbit row57.ts edges57 = true := by decide +kernel
theorem good57 : Good row57.ts := close _ _ valid57 orbit57 (And.intro good83 (And.intro good83 (And.intro good128 (And.intro good128 (And.intro good128 (And.intro good139 (And.intro good128 (And.intro good139 (And.intro good128 (And.intro good128 (And.intro good128 (And.intro good139 (And.intro good128 (And.intro good139 (True.intro)))))))))))))))
def edges58 : List Edge := [⟨13,⟨1,4,8,2,16,32,64⟩,row84.ts⟩,⟨14,⟨2,8,4,1,16,32,64⟩,row84.ts⟩,⟨19,⟨1,2,16,4,8,32,64⟩,row84.ts⟩,⟨22,⟨4,16,2,1,8,32,64⟩,row84.ts⟩,⟨25,⟨8,16,1,2,4,32,64⟩,row84.ts⟩,⟨38,⟨1,2,4,8,16,32,64⟩,row140.ts⟩,⟨41,⟨2,1,8,4,16,32,64⟩,row140.ts⟩,⟨44,⟨16,4,8,1,2,32,64⟩,row140.ts⟩,⟨49,⟨4,1,16,2,8,32,64⟩,row140.ts⟩,⟨50,⟨8,2,16,1,4,32,64⟩,row140.ts⟩,⟨70,⟨1,2,4,8,16,64,32⟩,row140.ts⟩,⟨73,⟨2,1,8,4,16,64,32⟩,row140.ts⟩,⟨76,⟨16,4,8,1,2,64,32⟩,row140.ts⟩,⟨81,⟨4,1,16,2,8,64,32⟩,row140.ts⟩,⟨82,⟨8,2,16,1,4,64,32⟩,row140.ts⟩]
theorem orbit58 : orbit row58.ts edges58 = true := by decide +kernel
theorem good58 : Good row58.ts := close _ _ valid58 orbit58 (And.intro good84 (And.intro good84 (And.intro good84 (And.intro good84 (And.intro good84 (And.intro good140 (And.intro good140 (And.intro good140 (And.intro good140 (And.intro good140 (And.intro good140 (And.intro good140 (And.intro good140 (And.intro good140 (And.intro good140 (True.intro))))))))))))))))
def edges59 : List Edge := [⟨13,⟨1,4,2,8,16,32,64⟩,row89.ts⟩,⟨14,⟨2,8,4,1,16,32,64⟩,row88.ts⟩,⟨19,⟨1,2,16,4,8,32,64⟩,row87.ts⟩,⟨22,⟨4,2,1,16,32,8,64⟩,row100.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row140.ts⟩,⟨35,⟨2,1,4,32,8,16,64⟩,row101.ts⟩,⟨41,⟨1,2,4,8,16,32,64⟩,row141.ts⟩,⟨44,⟨1,2,4,8,16,32,64⟩,row142.ts⟩,⟨49,⟨4,1,2,16,32,8,64⟩,row142.ts⟩,⟨50,⟨1,2,4,8,16,32,64⟩,row143.ts⟩,⟨67,⟨1,2,4,8,64,16,32⟩,row131.ts⟩,⟨70,⟨2,4,1,32,64,8,16⟩,row133.ts⟩,⟨76,⟨1,2,4,8,16,32,64⟩,row144.ts⟩,⟨82,⟨1,2,4,8,16,32,64⟩,row145.ts⟩]
theorem orbit59 : orbit row59.ts edges59 = true := by decide +kernel
theorem good59 : Good row59.ts := close _ _ valid59 orbit59 (And.intro good89 (And.intro good88 (And.intro good87 (And.intro good100 (And.intro good140 (And.intro good101 (And.intro good141 (And.intro good142 (And.intro good142 (And.intro good143 (And.intro good131 (And.intro good133 (And.intro good144 (And.intro good145 (True.intro)))))))))))))))
def edges60 : List Edge := [⟨13,⟨1,4,8,2,16,32,64⟩,row89.ts⟩,⟨14,⟨2,8,4,1,16,32,64⟩,row89.ts⟩,⟨22,⟨4,2,1,16,8,32,64⟩,row110.ts⟩,⟨25,⟨8,1,2,16,4,32,64⟩,row110.ts⟩,⟨28,⟨16,4,8,1,2,32,64⟩,row140.ts⟩,⟨35,⟨1,2,4,8,32,16,64⟩,row119.ts⟩,⟨38,⟨1,2,4,8,16,32,64⟩,row142.ts⟩,⟨41,⟨2,1,8,4,16,32,64⟩,row142.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row146.ts⟩,⟨50,⟨2,1,8,4,16,32,64⟩,row146.ts⟩,⟨70,⟨1,2,4,8,16,64,32⟩,row144.ts⟩,⟨73,⟨2,1,8,4,16,64,32⟩,row144.ts⟩,⟨76,⟨1,2,4,8,16,32,64⟩,row147.ts⟩]
theorem orbit60 : orbit row60.ts edges60 = true := by decide +kernel
theorem good60 : Good row60.ts := close _ _ valid60 orbit60 (And.intro good89 (And.intro good89 (And.intro good110 (And.intro good110 (And.intro good140 (And.intro good119 (And.intro good142 (And.intro good142 (And.intro good146 (And.intro good146 (And.intro good144 (And.intro good144 (And.intro good147 (True.intro))))))))))))))
def edges61 : List Edge := [⟨13,⟨1,4,2,8,16,32,64⟩,row90.ts⟩,⟨19,⟨1,2,16,4,8,32,64⟩,row86.ts⟩,⟨22,⟨4,2,1,16,8,32,64⟩,row109.ts⟩,⟨25,⟨8,1,16,2,4,32,64⟩,row108.ts⟩,⟨28,⟨4,1,16,2,8,32,64⟩,row140.ts⟩,⟨35,⟨1,2,4,32,8,16,64⟩,row126.ts⟩,⟨38,⟨4,1,2,16,32,8,64⟩,row142.ts⟩,⟨41,⟨2,1,8,4,16,32,64⟩,row143.ts⟩,⟨44,⟨1,2,4,8,16,32,64⟩,row146.ts⟩,⟨50,⟨1,2,4,8,16,32,64⟩,row148.ts⟩,⟨67,⟨1,2,4,8,64,16,32⟩,row132.ts⟩,⟨73,⟨2,1,8,4,16,64,32⟩,row145.ts⟩,⟨81,⟨1,16,4,32,64,2,8⟩,row136.ts⟩,⟨82,⟨1,2,4,8,16,32,64⟩,row149.ts⟩]
theorem orbit61 : orbit row61.ts edges61 = true := by decide +kernel
theorem good61 : Good row61.ts := close _ _ valid61 orbit61 (And.intro good90 (And.intro good86 (And.intro good109 (And.intro good108 (And.intro good140 (And.intro good126 (And.intro good142 (And.intro good143 (And.intro good146 (And.intro good148 (And.intro good132 (And.intro good145 (And.intro good136 (And.intro good149 (True.intro)))))))))))))))
def edges62 : List Edge := [⟨13,⟨1,4,2,8,16,32,64⟩,row103.ts⟩,⟨14,⟨2,4,1,8,32,16,64⟩,row103.ts⟩,⟨22,⟨4,2,1,16,32,8,64⟩,row104.ts⟩,⟨26,⟨1,2,4,8,16,32,64⟩,row144.ts⟩,⟨28,⟨1,4,2,16,8,32,64⟩,row145.ts⟩,⟨37,⟨4,1,2,32,16,8,64⟩,row104.ts⟩,⟨41,⟨2,1,4,8,32,16,64⟩,row144.ts⟩,⟨44,⟨2,4,1,32,8,16,64⟩,row145.ts⟩,⟨67,⟨1,2,4,8,64,16,32⟩,row121.ts⟩,⟨69,⟨1,4,2,64,16,8,32⟩,row131.ts⟩,⟨70,⟨2,4,1,64,32,8,16⟩,row131.ts⟩,⟨82,⟨1,2,4,8,16,32,64⟩,row150.ts⟩,⟨97,⟨2,1,4,8,32,16,64⟩,row150.ts⟩]
theorem orbit62 : orbit row62.ts edges62 = true := by decide +kernel
theorem good62 : Good row62.ts := close _ _ valid62 orbit62 (And.intro good103 (And.intro good103 (And.intro good104 (And.intro good144 (And.intro good145 (And.intro good104 (And.intro good144 (And.intro good145 (And.intro good121 (And.intro good131 (And.intro good131 (And.intro good150 (And.intro good150 (True.intro))))))))))))))
def edges63 : List Edge := [⟨13,⟨1,4,8,2,16,32,64⟩,row96.ts⟩,⟨19,⟨1,2,16,4,8,32,64⟩,row96.ts⟩,⟨25,⟨1,8,16,32,2,4,64⟩,row96.ts⟩,⟨26,⟨2,1,8,4,16,32,64⟩,row143.ts⟩,⟨28,⟨4,1,16,2,8,32,64⟩,row143.ts⟩,⟨35,⟨1,2,32,8,4,16,64⟩,row96.ts⟩,⟨37,⟨1,4,32,16,2,8,64⟩,row96.ts⟩,⟨38,⟨2,1,4,8,32,16,64⟩,row143.ts⟩,⟨44,⟨8,1,32,2,4,16,64⟩,row143.ts⟩,⟨50,⟨16,1,32,4,2,8,64⟩,row143.ts⟩,⟨67,⟨1,2,4,8,64,16,32⟩,row134.ts⟩,⟨69,⟨1,4,2,16,64,8,32⟩,row134.ts⟩,⟨73,⟨1,8,2,32,64,4,16⟩,row134.ts⟩,⟨81,⟨1,16,4,32,64,2,8⟩,row134.ts⟩,⟨97,⟨1,32,8,16,64,2,4⟩,row134.ts⟩]
theorem orbit63 : orbit row63.ts edges63 = true := by decide +kernel
theorem good63 : Good row63.ts := close _ _ valid63 orbit63 (And.intro good96 (And.intro good96 (And.intro good96 (And.intro good143 (And.intro good143 (And.intro good96 (And.intro good96 (And.intro good143 (And.intro good143 (And.intro good143 (And.intro good134 (And.intro good134 (And.intro good134 (And.intro good134 (And.intro good134 (True.intro))))))))))))))))
def edges64 : List Edge := [⟨14,⟨2,1,4,8,16,32,64⟩,row114.ts⟩,⟨19,⟨1,2,16,4,8,32,64⟩,row101.ts⟩,⟨25,⟨1,8,2,16,32,4,64⟩,row118.ts⟩,⟨26,⟨8,2,1,16,32,4,64⟩,row142.ts⟩,⟨28,⟨1,4,2,16,8,32,64⟩,row146.ts⟩,⟨35,⟨1,2,32,8,4,16,64⟩,row101.ts⟩,⟨37,⟨1,4,2,32,16,8,64⟩,row118.ts⟩,⟨38,⟨4,2,1,32,16,8,64⟩,row142.ts⟩,⟨44,⟨1,8,2,32,4,16,64⟩,row146.ts⟩,⟨49,⟨16,1,32,4,2,8,64⟩,row143.ts⟩,⟨67,⟨1,2,4,8,64,16,32⟩,row135.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row151.ts⟩,⟨97,⟨1,2,8,4,32,16,64⟩,row151.ts⟩]
theorem orbit64 : orbit row64.ts edges64 = true := by decide +kernel
theorem good64 : Good row64.ts := close _ _ valid64 orbit64 (And.intro good114 (And.intro good101 (And.intro good118 (And.intro good142 (And.intro good146 (And.intro good101 (And.intro good118 (And.intro good142 (And.intro good146 (And.intro good143 (And.intro good135 (And.intro good151 (And.intro good151 (True.intro))))))))))))))
def edges65 : List Edge := [⟨13,⟨1,4,8,2,16,32,64⟩,row97.ts⟩,⟨14,⟨2,1,4,8,16,32,64⟩,row115.ts⟩,⟨25,⟨1,8,2,16,32,4,64⟩,row130.ts⟩,⟨26,⟨2,1,8,4,16,32,64⟩,row144.ts⟩,⟨28,⟨1,4,2,16,8,32,64⟩,row149.ts⟩,⟨37,⟨1,4,2,32,16,8,64⟩,row130.ts⟩,⟨38,⟨2,1,4,8,32,16,64⟩,row144.ts⟩,⟨44,⟨1,8,2,32,4,16,64⟩,row149.ts⟩,⟨67,⟨1,2,4,8,64,16,32⟩,row122.ts⟩,⟨69,⟨1,4,2,64,16,8,32⟩,row132.ts⟩,⟨73,⟨1,8,2,64,32,4,16⟩,row132.ts⟩,⟨81,⟨1,4,2,16,8,64,32⟩,row151.ts⟩,⟨97,⟨1,8,2,32,4,64,16⟩,row151.ts⟩]
theorem orbit65 : orbit row65.ts edges65 = true := by decide +kernel
theorem good65 : Good row65.ts := close _ _ valid65 orbit65 (And.intro good97 (And.intro good115 (And.intro good130 (And.intro good144 (And.intro good149 (And.intro good130 (And.intro good144 (And.intro good149 (And.intro good122 (And.intro good132 (And.intro good132 (And.intro good151 (And.intro good151 (True.intro))))))))))))))
def edges66 : List Edge := [⟨13,⟨1,4,8,2,16,32,64⟩,row99.ts⟩,⟨19,⟨1,2,16,4,8,64,32⟩,row99.ts⟩,⟨25,⟨1,8,16,2,32,4,64⟩,row127.ts⟩,⟨26,⟨2,1,8,4,16,32,64⟩,row145.ts⟩,⟨28,⟨4,1,16,2,8,64,32⟩,row145.ts⟩,⟨35,⟨1,2,8,32,4,16,64⟩,row106.ts⟩,⟨37,⟨1,4,2,32,16,8,64⟩,row128.ts⟩,⟨49,⟨1,16,4,32,64,2,8⟩,row134.ts⟩,⟨50,⟨1,2,4,8,16,32,64⟩,row151.ts⟩,⟨67,⟨1,2,4,64,8,16,32⟩,row128.ts⟩,⟨69,⟨1,4,16,64,2,8,32⟩,row106.ts⟩,⟨73,⟨1,8,2,64,32,4,16⟩,row134.ts⟩,⟨76,⟨1,4,2,16,8,64,32⟩,row151.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row152.ts⟩]
theorem orbit66 : orbit row66.ts edges66 = true := by decide +kernel
theorem good66 : Good row66.ts := close _ _ valid66 orbit66 (And.intro good99 (And.intro good99 (And.intro good127 (And.intro good145 (And.intro good145 (And.intro good106 (And.intro good128 (And.intro good134 (And.intro good151 (And.intro good128 (And.intro good106 (And.intro good134 (And.intro good151 (And.intro good152 (True.intro)))))))))))))))
def edges67 : List Edge := [⟨14,⟨2,4,1,8,16,32,64⟩,row114.ts⟩,⟨22,⟨4,2,1,16,8,32,64⟩,row114.ts⟩,⟨25,⟨1,2,4,8,16,32,64⟩,row137.ts⟩,⟨26,⟨2,1,8,4,16,32,64⟩,row146.ts⟩,⟨28,⟨4,1,16,2,8,32,64⟩,row146.ts⟩,⟨35,⟨1,2,4,32,8,16,64⟩,row119.ts⟩,⟨37,⟨1,4,2,32,16,8,64⟩,row119.ts⟩,⟨38,⟨2,4,1,32,8,16,64⟩,row141.ts⟩,⟨41,⟨1,8,2,32,4,16,64⟩,row146.ts⟩,⟨49,⟨1,16,4,32,2,8,64⟩,row146.ts⟩,⟨70,⟨1,2,4,8,16,64,32⟩,row150.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row153.ts⟩]
theorem orbit67 : orbit row67.ts edges67 = true := by decide +kernel
theorem good67 : Good row67.ts := close _ _ valid67 orbit67 (And.intro good114 (And.intro good114 (And.intro good137 (And.intro good146 (And.intro good146 (And.intro good119 (And.intro good119 (And.intro good141 (And.intro good146 (And.intro good146 (And.intro good150 (And.intro good153 (True.intro)))))))))))))
def edges68 : List Edge := [⟨13,⟨1,4,8,2,16,32,64⟩,row102.ts⟩,⟨14,⟨2,4,8,1,32,64,16⟩,row113.ts⟩,⟨22,⟨4,1,2,16,8,32,64⟩,row116.ts⟩,⟨25,⟨1,2,4,8,16,32,64⟩,row138.ts⟩,⟨26,⟨1,2,4,8,16,32,64⟩,row147.ts⟩,⟨28,⟨4,8,16,32,64,1,2⟩,row136.ts⟩,⟨37,⟨4,1,32,2,16,8,64⟩,row132.ts⟩,⟨38,⟨2,4,1,32,8,16,64⟩,row145.ts⟩,⟨41,⟨1,8,2,32,4,16,64⟩,row149.ts⟩,⟨69,⟨4,1,64,2,16,8,32⟩,row132.ts⟩,⟨70,⟨2,4,1,64,8,16,32⟩,row145.ts⟩,⟨73,⟨1,8,2,64,4,16,32⟩,row149.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row154.ts⟩]
theorem orbit68 : orbit row68.ts edges68 = true := by decide +kernel
theorem good68 : Good row68.ts := close _ _ valid68 orbit68 (And.intro good102 (And.intro good113 (And.intro good116 (And.intro good138 (And.intro good147 (And.intro good136 (And.intro good132 (And.intro good145 (And.intro good149 (And.intro good132 (And.intro good145 (And.intro good149 (And.intro good154 (True.intro))))))))))))))
def edges69 : List Edge := [⟨13,⟨1,4,8,2,16,32,64⟩,row104.ts⟩,⟨25,⟨1,2,4,8,16,32,64⟩,row139.ts⟩,⟨35,⟨1,2,4,32,8,16,64⟩,row122.ts⟩,⟨37,⟨4,1,32,2,16,8,64⟩,row131.ts⟩,⟨38,⟨2,4,1,32,8,16,64⟩,row144.ts⟩,⟨41,⟨8,1,32,2,4,64,16⟩,row145.ts⟩,⟨49,⟨1,4,16,2,32,8,64⟩,row151.ts⟩,⟨50,⟨1,2,4,8,16,32,64⟩,row153.ts⟩,⟨69,⟨1,4,2,64,16,8,32⟩,row135.ts⟩,⟨70,⟨2,1,4,8,64,16,32⟩,row150.ts⟩,⟨73,⟨1,8,2,64,4,32,16⟩,row151.ts⟩,⟨76,⟨1,2,4,8,16,32,64⟩,row154.ts⟩]
theorem orbit69 : orbit row69.ts edges69 = true := by decide +kernel
theorem good69 : Good row69.ts := close _ _ valid69 orbit69 (And.intro good104 (And.intro good139 (And.intro good122 (And.intro good131 (And.intro good144 (And.intro good145 (And.intro good151 (And.intro good153 (And.intro good135 (And.intro good150 (And.intro good151 (And.intro good154 (True.intro)))))))))))))
def edges70 : List Edge := [⟨13,⟨1,4,8,2,16,32,64⟩,row111.ts⟩,⟨21,⟨16,4,1,8,32,2,64⟩,row142.ts⟩,⟨22,⟨4,2,16,1,8,32,64⟩,row146.ts⟩,⟨25,⟨16,8,1,4,32,2,64⟩,row142.ts⟩,⟨26,⟨8,2,16,1,4,32,64⟩,row146.ts⟩,⟨37,⟨32,4,1,8,16,2,64⟩,row142.ts⟩,⟨38,⟨4,2,32,1,8,16,64⟩,row146.ts⟩,⟨41,⟨32,8,1,4,16,2,64⟩,row142.ts⟩,⟨42,⟨8,2,32,1,4,16,64⟩,row146.ts⟩,⟨50,⟨1,2,4,8,16,32,64⟩,row155.ts⟩,⟨69,⟨1,2,4,8,64,16,32⟩,row154.ts⟩,⟨73,⟨1,2,8,4,64,16,32⟩,row154.ts⟩]
theorem orbit70 : orbit row70.ts edges70 = true := by decide +kernel
theorem good70 : Good row70.ts := close _ _ valid70 orbit70 (And.intro good111 (And.intro good142 (And.intro good146 (And.intro good142 (And.intro good146 (And.intro good142 (And.intro good146 (And.intro good142 (And.intro good146 (And.intro good155 (And.intro good154 (And.intro good154 (True.intro)))))))))))))
def edges71 : List Edge := [⟨13,⟨1,4,8,2,16,32,64⟩,row116.ts⟩,⟨19,⟨1,2,16,4,8,32,64⟩,row120.ts⟩,⟨21,⟨1,16,4,32,64,2,8⟩,row133.ts⟩,⟨22,⟨2,4,1,16,8,32,64⟩,row147.ts⟩,⟨25,⟨1,16,8,32,64,2,4⟩,row133.ts⟩,⟨26,⟨2,8,1,16,4,32,64⟩,row147.ts⟩,⟨37,⟨1,4,32,2,16,8,64⟩,row151.ts⟩,⟨41,⟨1,8,32,2,16,4,64⟩,row151.ts⟩,⟨50,⟨16,32,1,2,64,4,8⟩,row154.ts⟩,⟨69,⟨1,4,64,2,16,8,32⟩,row151.ts⟩,⟨73,⟨1,8,64,2,16,4,32⟩,row151.ts⟩,⟨82,⟨16,64,1,2,32,4,8⟩,row154.ts⟩]
theorem orbit71 : orbit row71.ts edges71 = true := by decide +kernel
theorem good71 : Good row71.ts := close _ _ valid71 orbit71 (And.intro good116 (And.intro good120 (And.intro good133 (And.intro good147 (And.intro good133 (And.intro good147 (And.intro good151 (And.intro good151 (And.intro good154 (And.intro good151 (And.intro good151 (And.intro good154 (True.intro)))))))))))))
def edges72 : List Edge := [⟨19,⟨1,2,16,4,8,32,64⟩,row121.ts⟩,⟨21,⟨4,1,16,2,8,32,64⟩,row144.ts⟩,⟨22,⟨4,2,16,1,8,64,32⟩,row144.ts⟩,⟨25,⟨8,1,16,2,4,32,64⟩,row144.ts⟩,⟨26,⟨8,2,16,1,4,64,32⟩,row144.ts⟩,⟨38,⟨2,1,4,8,32,16,64⟩,row153.ts⟩,⟨42,⟨2,1,8,4,32,16,64⟩,row153.ts⟩,⟨50,⟨16,32,2,1,64,4,8⟩,row154.ts⟩,⟨69,⟨1,2,4,8,64,16,32⟩,row153.ts⟩,⟨73,⟨1,2,8,4,64,16,32⟩,row153.ts⟩,⟨81,⟨16,64,1,2,32,4,8⟩,row154.ts⟩]
theorem orbit72 : orbit row72.ts edges72 = true := by decide +kernel
theorem good72 : Good row72.ts := close _ _ valid72 orbit72 (And.intro good121 (And.intro good144 (And.intro good144 (And.intro good144 (And.intro good144 (And.intro good153 (And.intro good153 (And.intro good154 (And.intro good153 (And.intro good153 (And.intro good154 (True.intro))))))))))))
def edges73 : List Edge := [⟨13,⟨1,4,8,2,16,64,32⟩,row150.ts⟩,⟨14,⟨2,4,8,1,32,64,16⟩,row150.ts⟩,⟨22,⟨4,2,16,1,32,8,64⟩,row153.ts⟩,⟨26,⟨8,2,16,32,1,4,64⟩,row153.ts⟩,⟨28,⟨16,4,8,32,1,64,2⟩,row150.ts⟩,⟨37,⟨4,1,32,2,16,8,64⟩,row153.ts⟩,⟨41,⟨8,1,32,16,2,4,64⟩,row153.ts⟩,⟨44,⟨32,4,8,16,2,64,1⟩,row150.ts⟩,⟨82,⟨1,2,4,8,16,32,64⟩,row156.ts⟩,⟨97,⟨2,1,4,8,32,16,64⟩,row156.ts⟩]
theorem orbit73 : orbit row73.ts edges73 = true := by decide +kernel
theorem good73 : Good row73.ts := close _ _ valid73 orbit73 (And.intro good150 (And.intro good150 (And.intro good153 (And.intro good153 (And.intro good150 (And.intro good153 (And.intro good153 (And.intro good150 (And.intro good156 (And.intro good156 (True.intro)))))))))))
def edges11 : List Edge := [⟨19,⟨1,2,4,8,16,32,64⟩,row31.ts⟩,⟨21,⟨1,4,2,8,16,32,64⟩,row31.ts⟩,⟨22,⟨2,4,1,8,16,32,64⟩,row31.ts⟩,⟨25,⟨1,8,2,4,16,32,64⟩,row31.ts⟩,⟨26,⟨2,8,1,4,16,32,64⟩,row31.ts⟩,⟨28,⟨4,8,1,2,16,32,64⟩,row31.ts⟩,⟨35,⟨1,2,4,8,32,16,64⟩,row31.ts⟩,⟨37,⟨1,4,2,8,32,16,64⟩,row31.ts⟩,⟨38,⟨2,4,1,8,32,16,64⟩,row31.ts⟩,⟨41,⟨1,8,2,4,32,16,64⟩,row31.ts⟩,⟨42,⟨2,8,1,4,32,16,64⟩,row31.ts⟩,⟨44,⟨4,8,1,2,32,16,64⟩,row31.ts⟩,⟨67,⟨1,2,4,8,64,16,32⟩,row31.ts⟩,⟨69,⟨1,4,2,8,64,16,32⟩,row31.ts⟩,⟨70,⟨2,4,1,8,64,16,32⟩,row31.ts⟩,⟨73,⟨1,8,2,4,64,16,32⟩,row31.ts⟩,⟨74,⟨2,8,1,4,64,16,32⟩,row31.ts⟩,⟨76,⟨4,8,1,2,64,16,32⟩,row31.ts⟩]
theorem orbit11 : orbit row11.ts edges11 = true := by decide +kernel
theorem good11 : Good row11.ts := close _ _ valid11 orbit11 (And.intro good31 (And.intro good31 (And.intro good31 (And.intro good31 (And.intro good31 (And.intro good31 (And.intro good31 (And.intro good31 (And.intro good31 (And.intro good31 (And.intro good31 (And.intro good31 (And.intro good31 (And.intro good31 (And.intro good31 (And.intro good31 (And.intro good31 (And.intro good31 (True.intro)))))))))))))))))))
def edges12 : List Edge := [⟨14,⟨1,2,4,8,16,32,64⟩,row31.ts⟩,⟨21,⟨1,2,4,8,16,32,64⟩,row32.ts⟩,⟨22,⟨1,2,4,8,16,32,64⟩,row33.ts⟩,⟨25,⟨1,2,8,4,16,32,64⟩,row32.ts⟩,⟨26,⟨1,2,8,4,16,32,64⟩,row33.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row34.ts⟩,⟨35,⟨1,2,4,8,16,32,64⟩,row35.ts⟩,⟨37,⟨1,2,4,8,16,32,64⟩,row36.ts⟩,⟨38,⟨1,2,4,8,16,32,64⟩,row37.ts⟩,⟨41,⟨1,2,8,4,16,32,64⟩,row36.ts⟩,⟨42,⟨1,2,8,4,16,32,64⟩,row37.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row38.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row35.ts⟩,⟨69,⟨1,2,4,8,16,64,32⟩,row36.ts⟩,⟨70,⟨1,2,4,8,16,64,32⟩,row37.ts⟩,⟨73,⟨1,2,8,4,16,64,32⟩,row36.ts⟩,⟨74,⟨1,2,8,4,16,64,32⟩,row37.ts⟩,⟨81,⟨1,2,4,8,16,64,32⟩,row38.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row39.ts⟩]
theorem orbit12 : orbit row12.ts edges12 = true := by decide +kernel
theorem good12 : Good row12.ts := close _ _ valid12 orbit12 (And.intro good31 (And.intro good32 (And.intro good33 (And.intro good32 (And.intro good33 (And.intro good34 (And.intro good35 (And.intro good36 (And.intro good37 (And.intro good36 (And.intro good37 (And.intro good38 (And.intro good35 (And.intro good36 (And.intro good37 (And.intro good36 (And.intro good37 (And.intro good38 (And.intro good39 (True.intro))))))))))))))))))))
def edges13 : List Edge := [⟨14,⟨2,4,1,8,16,32,64⟩,row31.ts⟩,⟨19,⟨1,2,4,8,16,32,64⟩,row33.ts⟩,⟨21,⟨1,4,2,8,16,32,64⟩,row33.ts⟩,⟨25,⟨1,8,2,4,16,32,64⟩,row34.ts⟩,⟨26,⟨1,2,4,8,16,32,64⟩,row40.ts⟩,⟨28,⟨1,4,2,8,16,32,64⟩,row40.ts⟩,⟨35,⟨1,2,4,8,32,16,64⟩,row37.ts⟩,⟨37,⟨1,4,2,8,32,16,64⟩,row37.ts⟩,⟨38,⟨1,2,4,8,16,32,64⟩,row41.ts⟩,⟨42,⟨1,2,4,8,16,32,64⟩,row42.ts⟩,⟨44,⟨1,4,2,8,16,32,64⟩,row42.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row43.ts⟩,⟨67,⟨1,2,4,8,64,16,32⟩,row37.ts⟩,⟨69,⟨1,4,2,8,64,16,32⟩,row37.ts⟩,⟨70,⟨1,2,4,8,16,64,32⟩,row41.ts⟩,⟨74,⟨1,2,4,8,16,64,32⟩,row42.ts⟩,⟨76,⟨1,4,2,8,16,64,32⟩,row42.ts⟩,⟨81,⟨1,2,4,8,16,64,32⟩,row43.ts⟩]
theorem orbit13 : orbit row13.ts edges13 = true := by decide +kernel
theorem good13 : Good row13.ts := close _ _ valid13 orbit13 (And.intro good31 (And.intro good33 (And.intro good33 (And.intro good34 (And.intro good40 (And.intro good40 (And.intro good37 (And.intro good37 (And.intro good41 (And.intro good42 (And.intro good42 (And.intro good43 (And.intro good37 (And.intro good37 (And.intro good41 (And.intro good42 (And.intro good42 (And.intro good43 (True.intro)))))))))))))))))))
def edges14 : List Edge := [⟨19,⟨1,2,4,8,16,32,64⟩,row38.ts⟩,⟨21,⟨1,4,2,8,16,32,64⟩,row38.ts⟩,⟨22,⟨1,2,4,8,16,32,64⟩,row43.ts⟩,⟨25,⟨1,8,2,4,16,32,64⟩,row38.ts⟩,⟨26,⟨1,2,8,4,16,32,64⟩,row43.ts⟩,⟨28,⟨1,4,8,2,16,32,64⟩,row43.ts⟩,⟨35,⟨1,2,4,8,32,16,64⟩,row38.ts⟩,⟨37,⟨1,4,2,8,32,16,64⟩,row38.ts⟩,⟨38,⟨1,2,4,8,32,16,64⟩,row43.ts⟩,⟨41,⟨1,8,2,4,32,16,64⟩,row38.ts⟩,⟨42,⟨1,2,8,4,32,16,64⟩,row43.ts⟩,⟨44,⟨1,4,8,2,32,16,64⟩,row43.ts⟩,⟨67,⟨1,2,4,8,64,16,32⟩,row39.ts⟩,⟨69,⟨1,4,2,8,64,16,32⟩,row39.ts⟩,⟨73,⟨1,8,2,4,64,16,32⟩,row39.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row44.ts⟩,⟨97,⟨1,2,4,8,32,16,64⟩,row44.ts⟩]
theorem orbit14 : orbit row14.ts edges14 = true := by decide +kernel
theorem good14 : Good row14.ts := close _ _ valid14 orbit14 (And.intro good38 (And.intro good38 (And.intro good43 (And.intro good38 (And.intro good43 (And.intro good43 (And.intro good38 (And.intro good38 (And.intro good43 (And.intro good38 (And.intro good43 (And.intro good43 (And.intro good39 (And.intro good39 (And.intro good39 (And.intro good44 (And.intro good44 (True.intro))))))))))))))))))
def edges15 : List Edge := [⟨13,⟨1,2,4,8,16,32,64⟩,row34.ts⟩,⟨14,⟨2,1,4,8,16,32,64⟩,row34.ts⟩,⟨21,⟨1,2,4,16,8,32,64⟩,row34.ts⟩,⟨22,⟨2,1,4,16,8,32,64⟩,row34.ts⟩,⟨25,⟨1,2,8,16,4,32,64⟩,row34.ts⟩,⟨26,⟨2,1,8,16,4,32,64⟩,row34.ts⟩,⟨37,⟨1,2,4,8,16,32,64⟩,row45.ts⟩,⟨38,⟨2,1,4,8,16,32,64⟩,row45.ts⟩,⟨41,⟨1,2,8,4,16,32,64⟩,row45.ts⟩,⟨42,⟨2,1,8,4,16,32,64⟩,row45.ts⟩,⟨49,⟨1,2,16,4,8,32,64⟩,row45.ts⟩,⟨50,⟨2,1,16,4,8,32,64⟩,row45.ts⟩,⟨69,⟨1,2,4,8,16,64,32⟩,row45.ts⟩,⟨70,⟨2,1,4,8,16,64,32⟩,row45.ts⟩,⟨73,⟨1,2,8,4,16,64,32⟩,row45.ts⟩,⟨74,⟨2,1,8,4,16,64,32⟩,row45.ts⟩,⟨81,⟨1,2,16,4,8,64,32⟩,row45.ts⟩,⟨82,⟨2,1,16,4,8,64,32⟩,row45.ts⟩]
theorem orbit15 : orbit row15.ts edges15 = true := by decide +kernel
theorem good15 : Good row15.ts := close _ _ valid15 orbit15 (And.intro good34 (And.intro good34 (And.intro good34 (And.intro good34 (And.intro good34 (And.intro good34 (And.intro good45 (And.intro good45 (And.intro good45 (And.intro good45 (And.intro good45 (And.intro good45 (And.intro good45 (And.intro good45 (And.intro good45 (And.intro good45 (And.intro good45 (And.intro good45 (True.intro)))))))))))))))))))
def edges16 : List Edge := [⟨13,⟨1,2,4,8,16,32,64⟩,row35.ts⟩,⟨14,⟨2,1,4,8,16,32,64⟩,row35.ts⟩,⟨21,⟨1,2,4,16,8,32,64⟩,row35.ts⟩,⟨22,⟨2,1,4,16,8,32,64⟩,row35.ts⟩,⟨25,⟨1,2,8,16,4,32,64⟩,row35.ts⟩,⟨26,⟨2,1,8,16,4,32,64⟩,row35.ts⟩,⟨37,⟨1,2,4,32,8,16,64⟩,row35.ts⟩,⟨38,⟨2,1,4,32,8,16,64⟩,row35.ts⟩,⟨41,⟨1,2,8,32,4,16,64⟩,row35.ts⟩,⟨42,⟨2,1,8,32,4,16,64⟩,row35.ts⟩,⟨49,⟨1,2,16,32,4,8,64⟩,row35.ts⟩,⟨50,⟨2,1,16,32,4,8,64⟩,row35.ts⟩,⟨67,⟨1,2,4,8,16,32,64⟩,row46.ts⟩,⟨69,⟨1,2,4,8,16,32,64⟩,row47.ts⟩,⟨70,⟨2,1,4,8,16,32,64⟩,row47.ts⟩,⟨73,⟨1,2,8,4,16,32,64⟩,row47.ts⟩,⟨74,⟨2,1,8,4,16,32,64⟩,row47.ts⟩,⟨81,⟨1,2,16,4,8,32,64⟩,row47.ts⟩,⟨82,⟨2,1,16,4,8,32,64⟩,row47.ts⟩,⟨97,⟨1,2,32,4,8,16,64⟩,row47.ts⟩,⟨98,⟨2,1,32,4,8,16,64⟩,row47.ts⟩]
theorem orbit16 : orbit row16.ts edges16 = true := by decide +kernel
theorem good16 : Good row16.ts := close _ _ valid16 orbit16 (And.intro good35 (And.intro good35 (And.intro good35 (And.intro good35 (And.intro good35 (And.intro good35 (And.intro good35 (And.intro good35 (And.intro good35 (And.intro good35 (And.intro good35 (And.intro good35 (And.intro good46 (And.intro good47 (And.intro good47 (And.intro good47 (And.intro good47 (And.intro good47 (And.intro good47 (And.intro good47 (And.intro good47 (True.intro))))))))))))))))))))))
def edges17 : List Edge := [⟨13,⟨1,2,4,8,16,32,64⟩,row36.ts⟩,⟨14,⟨2,1,4,8,16,32,64⟩,row37.ts⟩,⟨21,⟨1,2,4,16,8,32,64⟩,row36.ts⟩,⟨22,⟨2,1,4,16,8,32,64⟩,row37.ts⟩,⟨25,⟨1,2,8,16,4,32,64⟩,row38.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row45.ts⟩,⟨35,⟨1,2,4,32,8,16,64⟩,row35.ts⟩,⟨38,⟨4,1,2,32,8,16,64⟩,row41.ts⟩,⟨41,⟨1,2,4,8,16,32,64⟩,row48.ts⟩,⟨42,⟨1,2,4,8,16,32,64⟩,row49.ts⟩,⟨49,⟨1,2,4,16,8,32,64⟩,row48.ts⟩,⟨50,⟨1,2,4,16,8,32,64⟩,row49.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row47.ts⟩,⟨69,⟨1,2,4,8,16,32,64⟩,row50.ts⟩,⟨70,⟨1,2,4,8,16,32,64⟩,row51.ts⟩,⟨73,⟨1,2,4,8,16,32,64⟩,row52.ts⟩,⟨81,⟨1,2,4,16,8,32,64⟩,row52.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row53.ts⟩,⟨98,⟨1,2,4,8,16,32,64⟩,row54.ts⟩]
theorem orbit17 : orbit row17.ts edges17 = true := by decide +kernel
theorem good17 : Good row17.ts := close _ _ valid17 orbit17 (And.intro good36 (And.intro good37 (And.intro good36 (And.intro good37 (And.intro good38 (And.intro good45 (And.intro good35 (And.intro good41 (And.intro good48 (And.intro good49 (And.intro good48 (And.intro good49 (And.intro good47 (And.intro good50 (And.intro good51 (And.intro good52 (And.intro good52 (And.intro good53 (And.intro good54 (True.intro))))))))))))))))))))
def edges18 : List Edge := [⟨13,⟨1,2,4,8,16,32,64⟩,row39.ts⟩,⟨21,⟨1,2,4,16,8,32,64⟩,row39.ts⟩,⟨25,⟨1,2,8,16,4,32,64⟩,row39.ts⟩,⟨35,⟨1,2,32,4,8,16,64⟩,row47.ts⟩,⟨37,⟨1,2,4,8,16,32,64⟩,row53.ts⟩,⟨38,⟨2,1,4,8,16,32,64⟩,row54.ts⟩,⟨41,⟨1,2,8,4,16,32,64⟩,row53.ts⟩,⟨42,⟨2,1,8,4,16,32,64⟩,row54.ts⟩,⟨49,⟨1,2,16,4,8,32,64⟩,row53.ts⟩,⟨50,⟨2,1,16,4,8,32,64⟩,row54.ts⟩,⟨67,⟨1,2,64,4,8,16,32⟩,row47.ts⟩,⟨69,⟨1,2,4,8,16,64,32⟩,row53.ts⟩,⟨70,⟨2,1,4,8,16,64,32⟩,row54.ts⟩,⟨73,⟨1,2,8,4,16,64,32⟩,row53.ts⟩,⟨74,⟨2,1,8,4,16,64,32⟩,row54.ts⟩,⟨81,⟨1,2,16,4,8,64,32⟩,row53.ts⟩,⟨82,⟨2,1,16,4,8,64,32⟩,row54.ts⟩,⟨98,⟨1,2,4,8,16,32,64⟩,row55.ts⟩]
theorem orbit18 : orbit row18.ts edges18 = true := by decide +kernel
theorem good18 : Good row18.ts := close _ _ valid18 orbit18 (And.intro good39 (And.intro good39 (And.intro good39 (And.intro good47 (And.intro good53 (And.intro good54 (And.intro good53 (And.intro good54 (And.intro good53 (And.intro good54 (And.intro good47 (And.intro good53 (And.intro good54 (And.intro good53 (And.intro good54 (And.intro good53 (And.intro good54 (And.intro good55 (True.intro)))))))))))))))))))
def edges19 : List Edge := [⟨13,⟨1,4,8,2,16,32,64⟩,row32.ts⟩,⟨14,⟨2,1,4,8,16,32,64⟩,row40.ts⟩,⟨19,⟨1,2,16,4,8,32,64⟩,row32.ts⟩,⟨22,⟨4,1,2,16,8,32,64⟩,row40.ts⟩,⟨26,⟨8,1,2,16,4,32,64⟩,row40.ts⟩,⟨28,⟨16,1,4,8,2,32,64⟩,row40.ts⟩,⟨35,⟨1,2,4,8,32,16,64⟩,row48.ts⟩,⟨37,⟨1,4,2,16,32,8,64⟩,row48.ts⟩,⟨41,⟨1,8,2,16,32,4,64⟩,row48.ts⟩,⟨44,⟨1,2,4,8,16,32,64⟩,row56.ts⟩,⟨49,⟨1,16,4,8,32,2,64⟩,row48.ts⟩,⟨50,⟨1,4,2,16,8,32,64⟩,row56.ts⟩,⟨67,⟨1,2,4,8,64,16,32⟩,row48.ts⟩,⟨69,⟨1,4,2,16,64,8,32⟩,row48.ts⟩,⟨73,⟨1,8,2,16,64,4,32⟩,row48.ts⟩,⟨76,⟨1,2,4,8,16,64,32⟩,row56.ts⟩,⟨81,⟨1,16,4,8,64,2,32⟩,row48.ts⟩,⟨82,⟨1,4,2,16,8,64,32⟩,row56.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row57.ts⟩]
theorem orbit19 : orbit row19.ts edges19 = true := by decide +kernel
theorem good19 : Good row19.ts := close _ _ valid19 orbit19 (And.intro good32 (And.intro good40 (And.intro good32 (And.intro good40 (And.intro good40 (And.intro good40 (And.intro good48 (And.intro good48 (And.intro good48 (And.intro good56 (And.intro good48 (And.intro good56 (And.intro good48 (And.intro good48 (And.intro good48 (And.intro good56 (And.intro good48 (And.intro good56 (And.intro good57 (True.intro))))))))))))))))))))
def edges20 : List Edge := [⟨13,⟨1,4,2,8,16,32,64⟩,row34.ts⟩,⟨14,⟨2,8,1,4,16,32,64⟩,row34.ts⟩,⟨19,⟨1,2,16,4,8,32,64⟩,row33.ts⟩,⟨22,⟨4,2,1,16,8,32,64⟩,row40.ts⟩,⟨25,⟨8,1,2,16,4,32,64⟩,row40.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row58.ts⟩,⟨35,⟨1,2,4,8,32,16,64⟩,row49.ts⟩,⟨38,⟨1,2,4,8,16,32,64⟩,row59.ts⟩,⟨41,⟨2,1,8,4,16,32,64⟩,row59.ts⟩,⟨44,⟨1,2,4,8,16,32,64⟩,row60.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row61.ts⟩,⟨50,⟨2,1,8,4,16,32,64⟩,row61.ts⟩,⟨67,⟨1,2,4,8,64,16,32⟩,row49.ts⟩,⟨70,⟨1,2,4,8,16,64,32⟩,row59.ts⟩,⟨73,⟨2,1,8,4,16,64,32⟩,row59.ts⟩,⟨76,⟨1,2,4,8,16,64,32⟩,row60.ts⟩,⟨81,⟨1,2,4,8,16,64,32⟩,row61.ts⟩,⟨82,⟨2,1,8,4,16,64,32⟩,row61.ts⟩]
theorem orbit20 : orbit row20.ts edges20 = true := by decide +kernel
theorem good20 : Good row20.ts := close _ _ valid20 orbit20 (And.intro good34 (And.intro good34 (And.intro good33 (And.intro good40 (And.intro good40 (And.intro good58 (And.intro good49 (And.intro good59 (And.intro good59 (And.intro good60 (And.intro good61 (And.intro good61 (And.intro good49 (And.intro good59 (And.intro good59 (And.intro good60 (And.intro good61 (And.intro good61 (True.intro)))))))))))))))))))
def edges21 : List Edge := [⟨13,⟨1,4,2,8,16,32,64⟩,row37.ts⟩,⟨14,⟨2,4,1,8,32,16,64⟩,row37.ts⟩,⟨19,⟨1,2,4,16,8,32,64⟩,row37.ts⟩,⟨22,⟨4,2,1,16,32,8,64⟩,row37.ts⟩,⟨26,⟨1,2,4,8,16,32,64⟩,row59.ts⟩,⟨28,⟨1,4,2,16,8,32,64⟩,row59.ts⟩,⟨35,⟨2,1,4,32,8,16,64⟩,row37.ts⟩,⟨37,⟨4,1,2,32,16,8,64⟩,row37.ts⟩,⟨41,⟨2,1,4,8,32,16,64⟩,row59.ts⟩,⟨44,⟨2,4,1,32,8,16,64⟩,row59.ts⟩,⟨49,⟨4,1,2,16,32,8,64⟩,row59.ts⟩,⟨50,⟨4,2,1,32,16,8,64⟩,row59.ts⟩,⟨67,⟨1,2,4,8,64,16,32⟩,row51.ts⟩,⟨69,⟨1,4,2,16,64,8,32⟩,row51.ts⟩,⟨70,⟨2,4,1,32,64,8,16⟩,row51.ts⟩,⟨76,⟨1,2,4,8,16,32,64⟩,row62.ts⟩,⟨82,⟨1,4,2,16,8,32,64⟩,row62.ts⟩,⟨97,⟨2,4,1,32,8,16,64⟩,row62.ts⟩]
theorem orbit21 : orbit row21.ts edges21 = true := by decide +kernel
theorem good21 : Good row21.ts := close _ _ valid21 orbit21 (And.intro good37 (And.intro good37 (And.intro good37 (And.intro good37 (And.intro good59 (And.intro good59 (And.intro good37 (And.intro good37 (And.intro good59 (And.intro good59 (And.intro good59 (And.intro good59 (And.intro good51 (And.intro good51 (And.intro good51 (And.intro good62 (And.intro good62 (And.intro good62 (True.intro)))))))))))))))))))
def edges22 : List Edge := [⟨13,⟨1,4,8,2,16,32,64⟩,row36.ts⟩,⟨14,⟨2,1,4,8,16,32,64⟩,row42.ts⟩,⟨19,⟨1,2,4,16,8,32,64⟩,row38.ts⟩,⟨25,⟨1,8,2,16,32,4,64⟩,row48.ts⟩,⟨26,⟨2,1,8,4,16,32,64⟩,row59.ts⟩,⟨28,⟨1,4,2,16,8,32,64⟩,row61.ts⟩,⟨35,⟨1,2,8,32,4,16,64⟩,row38.ts⟩,⟨37,⟨1,4,2,32,16,8,64⟩,row48.ts⟩,⟨38,⟨2,1,4,8,32,16,64⟩,row59.ts⟩,⟨44,⟨1,8,2,32,4,16,64⟩,row61.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row63.ts⟩,⟨50,⟨1,2,4,8,16,32,64⟩,row64.ts⟩,⟨67,⟨1,2,4,8,64,16,32⟩,row52.ts⟩,⟨69,⟨1,4,2,16,64,8,32⟩,row53.ts⟩,⟨73,⟨1,8,2,32,64,4,16⟩,row53.ts⟩,⟨76,⟨1,2,4,8,16,32,64⟩,row65.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row66.ts⟩,⟨97,⟨1,2,8,4,32,16,64⟩,row66.ts⟩]
theorem orbit22 : orbit row22.ts edges22 = true := by decide +kernel
theorem good22 : Good row22.ts := close _ _ valid22 orbit22 (And.intro good36 (And.intro good42 (And.intro good38 (And.intro good48 (And.intro good59 (And.intro good61 (And.intro good38 (And.intro good48 (And.intro good59 (And.intro good61 (And.intro good63 (And.intro good64 (And.intro good52 (And.intro good53 (And.intro good53 (And.intro good65 (And.intro good66 (And.intro good66 (True.intro)))))))))))))))))))
def edges23 : List Edge := [⟨13,⟨1,4,8,2,16,32,64⟩,row37.ts⟩,⟨14,⟨2,4,1,8,16,32,64⟩,row42.ts⟩,⟨22,⟨4,1,2,16,8,32,64⟩,row43.ts⟩,⟨25,⟨1,2,4,8,16,32,64⟩,row56.ts⟩,⟨26,⟨1,2,4,8,16,32,64⟩,row60.ts⟩,⟨28,⟨4,1,16,2,8,32,64⟩,row61.ts⟩,⟨35,⟨1,2,4,8,32,16,64⟩,row45.ts⟩,⟨37,⟨1,4,2,32,16,8,64⟩,row49.ts⟩,⟨38,⟨2,4,1,32,8,16,64⟩,row59.ts⟩,⟨41,⟨1,8,2,32,4,16,64⟩,row61.ts⟩,⟨49,⟨1,4,2,16,8,32,64⟩,row64.ts⟩,⟨50,⟨1,2,4,8,16,32,64⟩,row67.ts⟩,⟨69,⟨1,4,2,16,64,8,32⟩,row54.ts⟩,⟨70,⟨1,2,4,8,16,64,32⟩,row62.ts⟩,⟨73,⟨1,2,4,8,16,64,32⟩,row65.ts⟩,⟨76,⟨1,2,4,8,16,32,64⟩,row68.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row69.ts⟩]
theorem orbit23 : orbit row23.ts edges23 = true := by decide +kernel
theorem good23 : Good row23.ts := close _ _ valid23 orbit23 (And.intro good37 (And.intro good42 (And.intro good43 (And.intro good56 (And.intro good60 (And.intro good61 (And.intro good45 (And.intro good49 (And.intro good59 (And.intro good61 (And.intro good64 (And.intro good67 (And.intro good54 (And.intro good62 (And.intro good65 (And.intro good68 (And.intro good69 (True.intro))))))))))))))))))
def edges24 : List Edge := [⟨13,⟨1,4,2,8,16,32,64⟩,row39.ts⟩,⟨19,⟨1,2,4,16,8,32,64⟩,row39.ts⟩,⟨25,⟨1,2,4,8,16,32,64⟩,row57.ts⟩,⟨35,⟨1,2,4,32,8,16,64⟩,row52.ts⟩,⟨37,⟨1,4,2,32,16,8,64⟩,row52.ts⟩,⟨38,⟨2,4,1,32,8,16,64⟩,row62.ts⟩,⟨41,⟨1,2,8,4,32,16,64⟩,row66.ts⟩,⟨44,⟨1,2,4,8,16,32,64⟩,row69.ts⟩,⟨49,⟨1,4,16,2,32,8,64⟩,row66.ts⟩,⟨50,⟨1,4,2,16,8,32,64⟩,row69.ts⟩,⟨67,⟨1,2,4,64,8,16,32⟩,row52.ts⟩,⟨69,⟨1,4,2,64,16,8,32⟩,row52.ts⟩,⟨70,⟨2,4,1,64,8,16,32⟩,row62.ts⟩,⟨73,⟨1,2,8,4,64,16,32⟩,row66.ts⟩,⟨76,⟨1,2,4,8,16,64,32⟩,row69.ts⟩,⟨81,⟨1,4,16,2,64,8,32⟩,row66.ts⟩,⟨82,⟨1,4,2,16,8,64,32⟩,row69.ts⟩]
theorem orbit24 : orbit row24.ts edges24 = true := by decide +kernel
theorem good24 : Good row24.ts := close _ _ valid24 orbit24 (And.intro good39 (And.intro good39 (And.intro good57 (And.intro good52 (And.intro good52 (And.intro good62 (And.intro good66 (And.intro good69 (And.intro good66 (And.intro good69 (And.intro good52 (And.intro good52 (And.intro good62 (And.intro good66 (And.intro good69 (And.intro good66 (And.intro good69 (True.intro))))))))))))))))))
def edges25 : List Edge := [⟨13,⟨1,4,8,2,16,32,64⟩,row41.ts⟩,⟨14,⟨2,4,8,1,16,32,64⟩,row41.ts⟩,⟨21,⟨4,1,16,2,8,32,64⟩,row61.ts⟩,⟨22,⟨4,2,16,1,8,32,64⟩,row61.ts⟩,⟨25,⟨8,1,16,2,4,32,64⟩,row61.ts⟩,⟨26,⟨8,2,16,1,4,32,64⟩,row61.ts⟩,⟨37,⟨4,1,32,2,8,16,64⟩,row61.ts⟩,⟨38,⟨4,2,32,1,8,16,64⟩,row61.ts⟩,⟨41,⟨8,1,32,2,4,16,64⟩,row61.ts⟩,⟨42,⟨8,2,32,1,4,16,64⟩,row61.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row70.ts⟩,⟨50,⟨2,1,4,8,16,32,64⟩,row70.ts⟩,⟨69,⟨1,2,4,8,64,16,32⟩,row68.ts⟩,⟨70,⟨2,1,4,8,64,16,32⟩,row68.ts⟩,⟨73,⟨1,2,8,4,64,16,32⟩,row68.ts⟩,⟨74,⟨2,1,8,4,64,16,32⟩,row68.ts⟩,⟨76,⟨4,8,16,32,64,1,2⟩,row55.ts⟩]
theorem orbit25 : orbit row25.ts edges25 = true := by decide +kernel
theorem good25 : Good row25.ts := close _ _ valid25 orbit25 (And.intro good41 (And.intro good41 (And.intro good61 (And.intro good61 (And.intro good61 (And.intro good61 (And.intro good61 (And.intro good61 (And.intro good61 (And.intro good61 (And.intro good70 (And.intro good70 (And.intro good68 (And.intro good68 (And.intro good68 (And.intro good68 (And.intro good55 (True.intro))))))))))))))))))
def edges26 : List Edge := [⟨13,⟨1,4,8,2,16,32,64⟩,row43.ts⟩,⟨19,⟨1,2,16,4,8,32,64⟩,row45.ts⟩,⟨21,⟨4,1,16,2,8,32,64⟩,row59.ts⟩,⟨22,⟨2,4,1,16,8,32,64⟩,row60.ts⟩,⟨25,⟨8,1,16,2,4,32,64⟩,row59.ts⟩,⟨26,⟨2,8,1,16,4,32,64⟩,row60.ts⟩,⟨37,⟨1,4,2,32,8,16,64⟩,row64.ts⟩,⟨38,⟨2,1,4,8,32,16,64⟩,row67.ts⟩,⟨41,⟨1,8,2,32,4,16,64⟩,row64.ts⟩,⟨42,⟨2,1,8,4,32,16,64⟩,row67.ts⟩,⟨44,⟨1,2,4,8,16,32,64⟩,row70.ts⟩,⟨50,⟨16,32,1,2,4,8,64⟩,row70.ts⟩,⟨69,⟨1,2,4,8,64,16,32⟩,row69.ts⟩,⟨73,⟨1,2,8,4,64,16,32⟩,row69.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row71.ts⟩,⟨82,⟨1,2,4,8,16,32,64⟩,row72.ts⟩]
theorem orbit26 : orbit row26.ts edges26 = true := by decide +kernel
theorem good26 : Good row26.ts := close _ _ valid26 orbit26 (And.intro good43 (And.intro good45 (And.intro good59 (And.intro good60 (And.intro good59 (And.intro good60 (And.intro good64 (And.intro good67 (And.intro good64 (And.intro good67 (And.intro good70 (And.intro good70 (And.intro good69 (And.intro good69 (And.intro good71 (And.intro good72 (True.intro)))))))))))))))))
def edges27 : List Edge := [⟨13,⟨1,2,4,8,16,32,64⟩,row44.ts⟩,⟨19,⟨1,2,16,4,8,32,64⟩,row50.ts⟩,⟨21,⟨1,16,4,32,64,2,8⟩,row53.ts⟩,⟨22,⟨2,4,1,16,8,32,64⟩,row68.ts⟩,⟨25,⟨1,16,8,32,64,2,4⟩,row53.ts⟩,⟨26,⟨2,8,1,16,4,32,64⟩,row68.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row71.ts⟩,⟨35,⟨1,2,32,4,8,16,64⟩,row53.ts⟩,⟨37,⟨1,4,32,2,16,8,64⟩,row66.ts⟩,⟨41,⟨1,8,32,2,16,4,64⟩,row66.ts⟩,⟨50,⟨16,32,1,2,64,4,8⟩,row68.ts⟩,⟨67,⟨1,2,64,4,8,16,32⟩,row53.ts⟩,⟨69,⟨1,4,64,2,16,8,32⟩,row66.ts⟩,⟨73,⟨1,8,64,2,16,4,32⟩,row66.ts⟩,⟨82,⟨16,64,1,2,32,4,8⟩,row68.ts⟩,⟨97,⟨1,16,32,64,2,4,8⟩,row44.ts⟩,⟨98,⟨1,16,32,64,2,4,8⟩,row71.ts⟩]
theorem orbit27 : orbit row27.ts edges27 = true := by decide +kernel
theorem good27 : Good row27.ts := close _ _ valid27 orbit27 (And.intro good44 (And.intro good50 (And.intro good53 (And.intro good68 (And.intro good53 (And.intro good68 (And.intro good71 (And.intro good53 (And.intro good66 (And.intro good66 (And.intro good68 (And.intro good53 (And.intro good66 (And.intro good66 (And.intro good68 (And.intro good44 (And.intro good71 (True.intro))))))))))))))))))
def edges28 : List Edge := [⟨19,⟨1,2,16,4,8,32,64⟩,row51.ts⟩,⟨21,⟨1,4,2,16,8,32,64⟩,row65.ts⟩,⟨22,⟨2,4,1,16,8,64,32⟩,row65.ts⟩,⟨25,⟨1,8,2,16,4,32,64⟩,row65.ts⟩,⟨26,⟨2,8,1,16,4,64,32⟩,row65.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row72.ts⟩,⟨35,⟨1,2,32,4,8,16,64⟩,row54.ts⟩,⟨38,⟨2,4,1,32,8,16,64⟩,row69.ts⟩,⟨42,⟨2,8,1,32,4,16,64⟩,row69.ts⟩,⟨50,⟨16,32,2,1,64,4,8⟩,row68.ts⟩,⟨67,⟨2,1,64,4,8,16,32⟩,row54.ts⟩,⟨69,⟨1,4,2,64,8,16,32⟩,row69.ts⟩,⟨73,⟨1,8,2,64,4,16,32⟩,row69.ts⟩,⟨81,⟨16,64,1,2,32,4,8⟩,row68.ts⟩,⟨97,⟨1,32,16,64,2,4,8⟩,row71.ts⟩,⟨98,⟨2,64,16,32,1,4,8⟩,row71.ts⟩]
theorem orbit28 : orbit row28.ts edges28 = true := by decide +kernel
theorem good28 : Good row28.ts := close _ _ valid28 orbit28 (And.intro good51 (And.intro good65 (And.intro good65 (And.intro good65 (And.intro good65 (And.intro good72 (And.intro good54 (And.intro good69 (And.intro good69 (And.intro good68 (And.intro good54 (And.intro good69 (And.intro good69 (And.intro good68 (And.intro good71 (And.intro good71 (True.intro)))))))))))))))))
def edges29 : List Edge := [⟨13,⟨1,4,8,2,16,32,64⟩,row67.ts⟩,⟨14,⟨2,4,8,1,32,16,64⟩,row67.ts⟩,⟨19,⟨1,2,16,4,8,32,64⟩,row67.ts⟩,⟨22,⟨4,2,16,1,32,8,64⟩,row67.ts⟩,⟨26,⟨8,2,16,32,1,4,64⟩,row67.ts⟩,⟨28,⟨16,4,8,32,1,2,64⟩,row67.ts⟩,⟨35,⟨2,1,32,4,8,16,64⟩,row67.ts⟩,⟨37,⟨4,1,32,2,16,8,64⟩,row67.ts⟩,⟨41,⟨8,1,32,16,2,4,64⟩,row67.ts⟩,⟨44,⟨32,4,8,16,2,1,64⟩,row67.ts⟩,⟨49,⟨16,1,32,8,4,2,64⟩,row67.ts⟩,⟨50,⟨32,2,16,8,4,1,64⟩,row67.ts⟩,⟨76,⟨1,2,4,8,16,32,64⟩,row73.ts⟩,⟨82,⟨1,4,2,16,8,32,64⟩,row73.ts⟩,⟨97,⟨2,4,1,32,8,16,64⟩,row73.ts⟩]
theorem orbit29 : orbit row29.ts edges29 = true := by decide +kernel
theorem good29 : Good row29.ts := close _ _ valid29 orbit29 (And.intro good67 (And.intro good67 (And.intro good67 (And.intro good67 (And.intro good67 (And.intro good67 (And.intro good67 (And.intro good67 (And.intro good67 (And.intro good67 (And.intro good67 (And.intro good67 (And.intro good73 (And.intro good73 (And.intro good73 (True.intro))))))))))))))))
def edges30 : List Edge := [⟨11,⟨1,2,8,4,16,32,64⟩,row62.ts⟩,⟨13,⟨1,4,8,2,16,64,32⟩,row62.ts⟩,⟨14,⟨2,4,8,1,32,64,16⟩,row62.ts⟩,⟨22,⟨2,4,1,16,8,32,64⟩,row72.ts⟩,⟨26,⟨8,16,2,1,32,4,64⟩,row69.ts⟩,⟨28,⟨8,16,4,1,64,2,32⟩,row69.ts⟩,⟨37,⟨1,4,2,32,8,16,64⟩,row72.ts⟩,⟨41,⟨8,32,1,2,16,4,64⟩,row69.ts⟩,⟨44,⟨8,32,4,2,64,1,16⟩,row69.ts⟩,⟨52,⟨1,2,4,8,16,32,64⟩,row73.ts⟩,⟨67,⟨1,2,4,64,8,16,32⟩,row72.ts⟩,⟨73,⟨8,64,1,4,16,2,32⟩,row69.ts⟩,⟨74,⟨8,64,2,4,32,1,16⟩,row69.ts⟩,⟨82,⟨1,4,2,8,16,64,32⟩,row73.ts⟩,⟨97,⟨2,4,1,8,32,64,16⟩,row73.ts⟩]
theorem orbit30 : orbit row30.ts edges30 = true := by decide +kernel
theorem good30 : Good row30.ts := close _ _ valid30 orbit30 (And.intro good62 (And.intro good62 (And.intro good62 (And.intro good72 (And.intro good69 (And.intro good69 (And.intro good72 (And.intro good69 (And.intro good69 (And.intro good73 (And.intro good72 (And.intro good69 (And.intro good69 (And.intro good73 (And.intro good73 (True.intro))))))))))))))))
def edges4 : List Edge := [⟨14,⟨1,2,4,8,16,32,64⟩,row11.ts⟩,⟨19,⟨1,2,4,8,16,32,64⟩,row12.ts⟩,⟨21,⟨1,4,2,8,16,32,64⟩,row12.ts⟩,⟨22,⟨1,2,4,8,16,32,64⟩,row13.ts⟩,⟨25,⟨1,8,2,4,16,32,64⟩,row12.ts⟩,⟨26,⟨1,2,8,4,16,32,64⟩,row13.ts⟩,⟨28,⟨1,4,8,2,16,32,64⟩,row13.ts⟩,⟨35,⟨1,2,4,8,32,16,64⟩,row12.ts⟩,⟨37,⟨1,4,2,8,32,16,64⟩,row12.ts⟩,⟨38,⟨1,2,4,8,32,16,64⟩,row13.ts⟩,⟨41,⟨1,8,2,4,32,16,64⟩,row12.ts⟩,⟨42,⟨1,2,8,4,32,16,64⟩,row13.ts⟩,⟨44,⟨1,4,8,2,32,16,64⟩,row13.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row14.ts⟩,⟨67,⟨1,2,4,8,64,16,32⟩,row12.ts⟩,⟨69,⟨1,4,2,8,64,16,32⟩,row12.ts⟩,⟨70,⟨1,2,4,8,64,16,32⟩,row13.ts⟩,⟨73,⟨1,8,2,4,64,16,32⟩,row12.ts⟩,⟨74,⟨1,2,8,4,64,16,32⟩,row13.ts⟩,⟨76,⟨1,4,8,2,64,16,32⟩,row13.ts⟩,⟨81,⟨1,2,4,8,16,64,32⟩,row14.ts⟩,⟨97,⟨1,2,4,8,32,64,16⟩,row14.ts⟩]
theorem orbit4 : orbit row4.ts edges4 = true := by decide +kernel
theorem good4 : Good row4.ts := close _ _ valid4 orbit4 (And.intro good11 (And.intro good12 (And.intro good12 (And.intro good13 (And.intro good12 (And.intro good13 (And.intro good13 (And.intro good12 (And.intro good12 (And.intro good13 (And.intro good12 (And.intro good13 (And.intro good13 (And.intro good14 (And.intro good12 (And.intro good12 (And.intro good13 (And.intro good12 (And.intro good13 (And.intro good13 (And.intro good14 (And.intro good14 (True.intro)))))))))))))))))))))))
def edges5 : List Edge := [⟨13,⟨1,2,4,8,16,32,64⟩,row12.ts⟩,⟨14,⟨2,1,4,8,16,32,64⟩,row12.ts⟩,⟨21,⟨1,2,4,16,8,32,64⟩,row12.ts⟩,⟨22,⟨2,1,4,16,8,32,64⟩,row12.ts⟩,⟨25,⟨1,2,8,16,4,32,64⟩,row12.ts⟩,⟨26,⟨2,1,8,16,4,32,64⟩,row12.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row15.ts⟩,⟨35,⟨1,2,4,8,16,32,64⟩,row16.ts⟩,⟨37,⟨1,2,4,8,16,32,64⟩,row17.ts⟩,⟨38,⟨2,1,4,8,16,32,64⟩,row17.ts⟩,⟨41,⟨1,2,8,4,16,32,64⟩,row17.ts⟩,⟨42,⟨2,1,8,4,16,32,64⟩,row17.ts⟩,⟨49,⟨1,2,16,4,8,32,64⟩,row17.ts⟩,⟨50,⟨2,1,16,4,8,32,64⟩,row17.ts⟩,⟨67,⟨1,2,4,8,16,64,32⟩,row16.ts⟩,⟨69,⟨1,2,4,8,16,64,32⟩,row17.ts⟩,⟨70,⟨2,1,4,8,16,64,32⟩,row17.ts⟩,⟨73,⟨1,2,8,4,16,64,32⟩,row17.ts⟩,⟨74,⟨2,1,8,4,16,64,32⟩,row17.ts⟩,⟨81,⟨1,2,16,4,8,64,32⟩,row17.ts⟩,⟨82,⟨2,1,16,4,8,64,32⟩,row17.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row18.ts⟩,⟨98,⟨2,1,4,8,16,32,64⟩,row18.ts⟩]
theorem orbit5 : orbit row5.ts edges5 = true := by decide +kernel
theorem good5 : Good row5.ts := close _ _ valid5 orbit5 (And.intro good12 (And.intro good12 (And.intro good12 (And.intro good12 (And.intro good12 (And.intro good12 (And.intro good15 (And.intro good16 (And.intro good17 (And.intro good17 (And.intro good17 (And.intro good17 (And.intro good17 (And.intro good17 (And.intro good16 (And.intro good17 (And.intro good17 (And.intro good17 (And.intro good17 (And.intro good17 (And.intro good17 (And.intro good18 (And.intro good18 (True.intro))))))))))))))))))))))))
def edges6 : List Edge := [⟨13,⟨1,4,2,8,16,32,64⟩,row12.ts⟩,⟨14,⟨2,1,4,8,16,32,64⟩,row13.ts⟩,⟨19,⟨1,2,4,16,8,32,64⟩,row12.ts⟩,⟨22,⟨4,1,2,16,8,32,64⟩,row13.ts⟩,⟨25,⟨1,2,4,8,16,32,64⟩,row19.ts⟩,⟨26,⟨1,2,4,8,16,32,64⟩,row20.ts⟩,⟨28,⟨1,4,2,16,8,32,64⟩,row20.ts⟩,⟨35,⟨1,2,4,8,32,16,64⟩,row17.ts⟩,⟨37,⟨1,4,2,16,32,8,64⟩,row17.ts⟩,⟨38,⟨1,2,4,8,16,32,64⟩,row21.ts⟩,⟨41,⟨1,2,4,8,16,32,64⟩,row22.ts⟩,⟨44,⟨1,2,4,8,16,32,64⟩,row23.ts⟩,⟨49,⟨1,4,2,16,8,32,64⟩,row22.ts⟩,⟨50,⟨1,4,2,16,8,32,64⟩,row23.ts⟩,⟨67,⟨1,2,4,8,64,16,32⟩,row17.ts⟩,⟨69,⟨1,4,2,16,64,8,32⟩,row17.ts⟩,⟨70,⟨1,2,4,8,16,64,32⟩,row21.ts⟩,⟨73,⟨1,2,4,8,16,64,32⟩,row22.ts⟩,⟨76,⟨1,2,4,8,16,64,32⟩,row23.ts⟩,⟨81,⟨1,4,2,16,8,64,32⟩,row22.ts⟩,⟨82,⟨1,4,2,16,8,64,32⟩,row23.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row24.ts⟩]
theorem orbit6 : orbit row6.ts edges6 = true := by decide +kernel
theorem good6 : Good row6.ts := close _ _ valid6 orbit6 (And.intro good12 (And.intro good13 (And.intro good12 (And.intro good13 (And.intro good19 (And.intro good20 (And.intro good20 (And.intro good17 (And.intro good17 (And.intro good21 (And.intro good22 (And.intro good23 (And.intro good22 (And.intro good23 (And.intro good17 (And.intro good17 (And.intro good21 (And.intro good22 (And.intro good23 (And.intro good22 (And.intro good23 (And.intro good24 (True.intro)))))))))))))))))))))))
def edges7 : List Edge := [⟨13,⟨1,4,8,2,16,32,64⟩,row13.ts⟩,⟨14,⟨2,4,8,1,16,32,64⟩,row13.ts⟩,⟨19,⟨1,2,4,8,16,32,64⟩,row15.ts⟩,⟨21,⟨1,4,2,16,8,32,64⟩,row20.ts⟩,⟨22,⟨2,4,1,16,8,32,64⟩,row20.ts⟩,⟨25,⟨1,8,2,16,4,32,64⟩,row20.ts⟩,⟨26,⟨2,8,1,16,4,32,64⟩,row20.ts⟩,⟨37,⟨1,2,4,8,32,16,64⟩,row23.ts⟩,⟨38,⟨2,1,4,8,32,16,64⟩,row23.ts⟩,⟨41,⟨1,2,8,4,32,16,64⟩,row23.ts⟩,⟨42,⟨2,1,8,4,32,16,64⟩,row23.ts⟩,⟨44,⟨1,2,4,8,16,32,64⟩,row25.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row26.ts⟩,⟨50,⟨2,1,4,8,16,32,64⟩,row26.ts⟩,⟨69,⟨1,2,4,8,64,16,32⟩,row23.ts⟩,⟨70,⟨2,1,4,8,64,16,32⟩,row23.ts⟩,⟨73,⟨1,2,8,4,64,16,32⟩,row23.ts⟩,⟨74,⟨2,1,8,4,64,16,32⟩,row23.ts⟩,⟨76,⟨1,2,4,8,16,64,32⟩,row25.ts⟩,⟨81,⟨1,2,4,8,16,64,32⟩,row26.ts⟩,⟨82,⟨2,1,4,8,16,64,32⟩,row26.ts⟩]
theorem orbit7 : orbit row7.ts edges7 = true := by decide +kernel
theorem good7 : Good row7.ts := close _ _ valid7 orbit7 (And.intro good13 (And.intro good13 (And.intro good15 (And.intro good20 (And.intro good20 (And.intro good20 (And.intro good20 (And.intro good23 (And.intro good23 (And.intro good23 (And.intro good23 (And.intro good25 (And.intro good26 (And.intro good26 (And.intro good23 (And.intro good23 (And.intro good23 (And.intro good23 (And.intro good25 (And.intro good26 (And.intro good26 (True.intro))))))))))))))))))))))
def edges8 : List Edge := [⟨13,⟨1,2,4,8,16,32,64⟩,row14.ts⟩,⟨19,⟨1,2,16,4,8,32,64⟩,row17.ts⟩,⟨21,⟨1,4,2,16,8,32,64⟩,row22.ts⟩,⟨22,⟨2,4,1,16,8,32,64⟩,row23.ts⟩,⟨25,⟨1,8,2,16,4,32,64⟩,row22.ts⟩,⟨26,⟨2,8,1,16,4,32,64⟩,row23.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row26.ts⟩,⟨35,⟨1,2,32,4,8,16,64⟩,row17.ts⟩,⟨37,⟨1,4,2,32,8,16,64⟩,row22.ts⟩,⟨38,⟨2,4,1,32,8,16,64⟩,row23.ts⟩,⟨41,⟨1,8,2,32,4,16,64⟩,row22.ts⟩,⟨42,⟨2,8,1,32,4,16,64⟩,row23.ts⟩,⟨44,⟨1,2,4,8,32,16,64⟩,row26.ts⟩,⟨50,⟨16,32,1,2,4,8,64⟩,row25.ts⟩,⟨67,⟨1,2,4,8,64,16,32⟩,row18.ts⟩,⟨69,⟨1,2,4,8,64,16,32⟩,row24.ts⟩,⟨73,⟨1,2,8,4,64,16,32⟩,row24.ts⟩,⟨81,⟨1,2,4,8,16,32,64⟩,row27.ts⟩,⟨82,⟨1,2,4,8,16,32,64⟩,row28.ts⟩,⟨97,⟨1,2,4,8,32,16,64⟩,row27.ts⟩,⟨98,⟨1,2,4,8,32,16,64⟩,row28.ts⟩]
theorem orbit8 : orbit row8.ts edges8 = true := by decide +kernel
theorem good8 : Good row8.ts := close _ _ valid8 orbit8 (And.intro good14 (And.intro good17 (And.intro good22 (And.intro good23 (And.intro good22 (And.intro good23 (And.intro good26 (And.intro good17 (And.intro good22 (And.intro good23 (And.intro good22 (And.intro good23 (And.intro good26 (And.intro good25 (And.intro good18 (And.intro good24 (And.intro good24 (And.intro good27 (And.intro good28 (And.intro good27 (And.intro good28 (True.intro))))))))))))))))))))))
def edges9 : List Edge := [⟨11,⟨1,2,8,4,16,32,64⟩,row21.ts⟩,⟨13,⟨1,4,8,2,16,32,64⟩,row23.ts⟩,⟨14,⟨2,4,8,1,32,16,64⟩,row23.ts⟩,⟨19,⟨1,16,2,8,4,32,64⟩,row23.ts⟩,⟨22,⟨2,4,1,16,8,32,64⟩,row26.ts⟩,⟨26,⟨8,16,2,1,32,4,64⟩,row23.ts⟩,⟨28,⟨8,16,1,4,2,32,64⟩,row26.ts⟩,⟨35,⟨2,32,1,8,4,16,64⟩,row23.ts⟩,⟨37,⟨1,4,2,32,8,16,64⟩,row26.ts⟩,⟨41,⟨8,32,1,2,16,4,64⟩,row23.ts⟩,⟨44,⟨8,32,2,4,1,16,64⟩,row26.ts⟩,⟨49,⟨1,16,8,32,2,4,64⟩,row26.ts⟩,⟨50,⟨2,32,8,16,1,4,64⟩,row26.ts⟩,⟨52,⟨1,2,4,8,16,32,64⟩,row29.ts⟩,⟨67,⟨1,2,4,64,8,16,32⟩,row28.ts⟩,⟨73,⟨1,8,16,64,2,4,32⟩,row28.ts⟩,⟨74,⟨2,8,32,64,1,4,16⟩,row28.ts⟩,⟨76,⟨1,2,4,8,16,32,64⟩,row30.ts⟩,⟨82,⟨1,8,16,2,4,32,64⟩,row30.ts⟩,⟨97,⟨2,8,32,1,4,16,64⟩,row30.ts⟩]
theorem orbit9 : orbit row9.ts edges9 = true := by decide +kernel
theorem good9 : Good row9.ts := close _ _ valid9 orbit9 (And.intro good21 (And.intro good23 (And.intro good23 (And.intro good23 (And.intro good26 (And.intro good23 (And.intro good26 (And.intro good23 (And.intro good26 (And.intro good23 (And.intro good26 (And.intro good26 (And.intro good26 (And.intro good29 (And.intro good28 (And.intro good28 (And.intro good28 (And.intro good30 (And.intro good30 (And.intro good30 (True.intro)))))))))))))))))))))
def edges10 : List Edge := [⟨11,⟨1,2,8,4,16,32,64⟩,row24.ts⟩,⟨13,⟨1,4,8,2,16,32,64⟩,row24.ts⟩,⟨19,⟨1,2,16,4,8,32,64⟩,row24.ts⟩,⟨21,⟨1,4,16,2,8,32,64⟩,row24.ts⟩,⟨35,⟨1,2,32,4,64,8,16⟩,row24.ts⟩,⟨37,⟨1,4,32,2,64,8,16⟩,row24.ts⟩,⟨41,⟨1,8,32,16,64,2,4⟩,row24.ts⟩,⟨42,⟨2,8,32,1,4,16,64⟩,row30.ts⟩,⟨44,⟨4,8,32,1,2,16,64⟩,row30.ts⟩,⟨49,⟨1,16,32,8,64,2,4⟩,row24.ts⟩,⟨50,⟨2,16,32,1,4,8,64⟩,row30.ts⟩,⟨52,⟨4,16,32,1,2,8,64⟩,row30.ts⟩,⟨67,⟨1,2,64,4,32,8,16⟩,row24.ts⟩,⟨69,⟨1,4,64,2,32,8,16⟩,row24.ts⟩,⟨73,⟨1,8,64,16,32,2,4⟩,row24.ts⟩,⟨74,⟨2,8,64,1,4,16,32⟩,row30.ts⟩,⟨76,⟨4,8,64,1,2,16,32⟩,row30.ts⟩,⟨81,⟨1,16,64,8,32,2,4⟩,row24.ts⟩,⟨82,⟨2,16,64,1,4,8,32⟩,row30.ts⟩,⟨84,⟨4,16,64,1,2,8,32⟩,row30.ts⟩]
theorem orbit10 : orbit row10.ts edges10 = true := by decide +kernel
theorem good10 : Good row10.ts := close _ _ valid10 orbit10 (And.intro good24 (And.intro good24 (And.intro good24 (And.intro good24 (And.intro good24 (And.intro good24 (And.intro good24 (And.intro good30 (And.intro good30 (And.intro good24 (And.intro good30 (And.intro good30 (And.intro good24 (And.intro good24 (And.intro good24 (And.intro good30 (And.intro good30 (And.intro good24 (And.intro good30 (And.intro good30 (True.intro)))))))))))))))))))))
def edges2 : List Edge := [⟨13,⟨1,2,4,8,16,32,64⟩,row4.ts⟩,⟨14,⟨2,1,4,8,16,32,64⟩,row4.ts⟩,⟨19,⟨1,2,4,8,16,32,64⟩,row5.ts⟩,⟨21,⟨1,2,4,8,16,32,64⟩,row6.ts⟩,⟨22,⟨2,1,4,8,16,32,64⟩,row6.ts⟩,⟨25,⟨1,2,8,4,16,32,64⟩,row6.ts⟩,⟨26,⟨2,1,8,4,16,32,64⟩,row6.ts⟩,⟨28,⟨1,2,4,8,16,32,64⟩,row7.ts⟩,⟨35,⟨1,2,4,8,32,16,64⟩,row5.ts⟩,⟨37,⟨1,2,4,8,32,16,64⟩,row6.ts⟩,⟨38,⟨2,1,4,8,32,16,64⟩,row6.ts⟩,⟨41,⟨1,2,8,4,32,16,64⟩,row6.ts⟩,⟨42,⟨2,1,8,4,32,16,64⟩,row6.ts⟩,⟨44,⟨1,2,4,8,32,16,64⟩,row7.ts⟩,⟨49,⟨1,2,4,8,16,32,64⟩,row8.ts⟩,⟨50,⟨2,1,4,8,16,32,64⟩,row8.ts⟩,⟨67,⟨1,2,4,8,64,16,32⟩,row5.ts⟩,⟨69,⟨1,2,4,8,64,16,32⟩,row6.ts⟩,⟨70,⟨2,1,4,8,64,16,32⟩,row6.ts⟩,⟨73,⟨1,2,8,4,64,16,32⟩,row6.ts⟩,⟨74,⟨2,1,8,4,64,16,32⟩,row6.ts⟩,⟨76,⟨1,2,4,8,64,16,32⟩,row7.ts⟩,⟨81,⟨1,2,4,8,16,64,32⟩,row8.ts⟩,⟨82,⟨2,1,4,8,16,64,32⟩,row8.ts⟩,⟨97,⟨1,2,4,8,32,64,16⟩,row8.ts⟩,⟨98,⟨2,1,4,8,32,64,16⟩,row8.ts⟩]
theorem orbit2 : orbit row2.ts edges2 = true := by decide +kernel
theorem good2 : Good row2.ts := close _ _ valid2 orbit2 (And.intro good4 (And.intro good4 (And.intro good5 (And.intro good6 (And.intro good6 (And.intro good6 (And.intro good6 (And.intro good7 (And.intro good5 (And.intro good6 (And.intro good6 (And.intro good6 (And.intro good6 (And.intro good7 (And.intro good8 (And.intro good8 (And.intro good5 (And.intro good6 (And.intro good6 (And.intro good6 (And.intro good6 (And.intro good7 (And.intro good8 (And.intro good8 (And.intro good8 (And.intro good8 (True.intro)))))))))))))))))))))))))))
def edges3 : List Edge := [⟨11,⟨1,2,8,4,16,32,64⟩,row6.ts⟩,⟨13,⟨1,4,8,2,16,32,64⟩,row6.ts⟩,⟨14,⟨2,4,1,8,16,32,64⟩,row7.ts⟩,⟨19,⟨1,2,16,4,8,32,64⟩,row6.ts⟩,⟨21,⟨1,4,16,2,8,32,64⟩,row6.ts⟩,⟨22,⟨2,4,1,16,8,32,64⟩,row7.ts⟩,⟨26,⟨8,16,1,2,4,32,64⟩,row7.ts⟩,⟨28,⟨8,16,1,4,2,32,64⟩,row7.ts⟩,⟨35,⟨1,2,4,32,8,16,64⟩,row8.ts⟩,⟨37,⟨1,4,2,32,8,16,64⟩,row8.ts⟩,⟨41,⟨1,8,16,32,2,4,64⟩,row8.ts⟩,⟨42,⟨1,2,4,8,16,32,64⟩,row9.ts⟩,⟨44,⟨1,4,2,8,16,32,64⟩,row9.ts⟩,⟨49,⟨1,16,8,32,2,4,64⟩,row8.ts⟩,⟨50,⟨1,2,4,16,8,32,64⟩,row9.ts⟩,⟨52,⟨1,4,2,16,8,32,64⟩,row9.ts⟩,⟨67,⟨1,2,4,64,8,16,32⟩,row8.ts⟩,⟨69,⟨1,4,2,64,8,16,32⟩,row8.ts⟩,⟨73,⟨1,8,16,64,2,4,32⟩,row8.ts⟩,⟨74,⟨1,2,4,8,16,64,32⟩,row9.ts⟩,⟨76,⟨1,4,2,8,16,64,32⟩,row9.ts⟩,⟨81,⟨1,16,8,64,2,4,32⟩,row8.ts⟩,⟨82,⟨1,2,4,16,8,64,32⟩,row9.ts⟩,⟨84,⟨1,4,2,16,8,64,32⟩,row9.ts⟩,⟨97,⟨1,2,4,8,16,32,64⟩,row10.ts⟩]
theorem orbit3 : orbit row3.ts edges3 = true := by decide +kernel
theorem good3 : Good row3.ts := close _ _ valid3 orbit3 (And.intro good6 (And.intro good6 (And.intro good7 (And.intro good6 (And.intro good6 (And.intro good7 (And.intro good7 (And.intro good7 (And.intro good8 (And.intro good8 (And.intro good8 (And.intro good9 (And.intro good9 (And.intro good8 (And.intro good9 (And.intro good9 (And.intro good8 (And.intro good8 (And.intro good8 (And.intro good9 (And.intro good9 (And.intro good8 (And.intro good9 (And.intro good9 (And.intro good10 (True.intro))))))))))))))))))))))))))
def edges1 : List Edge := [⟨11,⟨1,2,4,8,16,32,64⟩,row2.ts⟩,⟨13,⟨1,4,2,8,16,32,64⟩,row2.ts⟩,⟨14,⟨2,4,1,8,16,32,64⟩,row2.ts⟩,⟨19,⟨1,2,4,16,8,32,64⟩,row2.ts⟩,⟨21,⟨1,4,2,16,8,32,64⟩,row2.ts⟩,⟨22,⟨2,4,1,16,8,32,64⟩,row2.ts⟩,⟨25,⟨1,2,4,8,16,32,64⟩,row3.ts⟩,⟨26,⟨2,1,4,8,16,32,64⟩,row3.ts⟩,⟨28,⟨4,1,2,8,16,32,64⟩,row3.ts⟩,⟨35,⟨1,2,4,32,8,16,64⟩,row2.ts⟩,⟨37,⟨1,4,2,32,8,16,64⟩,row2.ts⟩,⟨38,⟨2,4,1,32,8,16,64⟩,row2.ts⟩,⟨41,⟨1,2,4,8,32,16,64⟩,row3.ts⟩,⟨42,⟨2,1,4,8,32,16,64⟩,row3.ts⟩,⟨44,⟨4,1,2,8,32,16,64⟩,row3.ts⟩,⟨49,⟨1,2,4,16,32,8,64⟩,row3.ts⟩,⟨50,⟨2,1,4,16,32,8,64⟩,row3.ts⟩,⟨52,⟨4,1,2,16,32,8,64⟩,row3.ts⟩,⟨67,⟨1,2,4,64,8,16,32⟩,row2.ts⟩,⟨69,⟨1,4,2,64,8,16,32⟩,row2.ts⟩,⟨70,⟨2,4,1,64,8,16,32⟩,row2.ts⟩,⟨73,⟨1,2,4,8,64,16,32⟩,row3.ts⟩,⟨74,⟨2,1,4,8,64,16,32⟩,row3.ts⟩,⟨76,⟨4,1,2,8,64,16,32⟩,row3.ts⟩,⟨81,⟨1,2,4,16,64,8,32⟩,row3.ts⟩,⟨82,⟨2,1,4,16,64,8,32⟩,row3.ts⟩,⟨84,⟨4,1,2,16,64,8,32⟩,row3.ts⟩,⟨97,⟨1,2,4,32,64,8,16⟩,row3.ts⟩,⟨98,⟨2,1,4,32,64,8,16⟩,row3.ts⟩,⟨100,⟨4,1,2,32,64,8,16⟩,row3.ts⟩]
theorem orbit1 : orbit row1.ts edges1 = true := by decide +kernel
theorem good1 : Good row1.ts := close _ _ valid1 orbit1 (And.intro good2 (And.intro good2 (And.intro good2 (And.intro good2 (And.intro good2 (And.intro good2 (And.intro good3 (And.intro good3 (And.intro good3 (And.intro good2 (And.intro good2 (And.intro good2 (And.intro good3 (And.intro good3 (And.intro good3 (And.intro good3 (And.intro good3 (And.intro good3 (And.intro good2 (And.intro good2 (And.intro good2 (And.intro good3 (And.intro good3 (And.intro good3 (And.intro good3 (And.intro good3 (And.intro good3 (And.intro good3 (And.intro good3 (And.intro good3 (True.intro)))))))))))))))))))))))))))))))
def edges0 : List Edge := [⟨7,⟨1,2,4,8,16,32,64⟩,row1.ts⟩,⟨11,⟨1,2,8,4,16,32,64⟩,row1.ts⟩,⟨13,⟨1,4,8,2,16,32,64⟩,row1.ts⟩,⟨14,⟨2,4,8,1,16,32,64⟩,row1.ts⟩,⟨19,⟨1,2,16,4,8,32,64⟩,row1.ts⟩,⟨21,⟨1,4,16,2,8,32,64⟩,row1.ts⟩,⟨22,⟨2,4,16,1,8,32,64⟩,row1.ts⟩,⟨25,⟨1,8,16,2,4,32,64⟩,row1.ts⟩,⟨26,⟨2,8,16,1,4,32,64⟩,row1.ts⟩,⟨28,⟨4,8,16,1,2,32,64⟩,row1.ts⟩,⟨35,⟨1,2,32,4,8,16,64⟩,row1.ts⟩,⟨37,⟨1,4,32,2,8,16,64⟩,row1.ts⟩,⟨38,⟨2,4,32,1,8,16,64⟩,row1.ts⟩,⟨41,⟨1,8,32,2,4,16,64⟩,row1.ts⟩,⟨42,⟨2,8,32,1,4,16,64⟩,row1.ts⟩,⟨44,⟨4,8,32,1,2,16,64⟩,row1.ts⟩,⟨49,⟨1,16,32,2,4,8,64⟩,row1.ts⟩,⟨50,⟨2,16,32,1,4,8,64⟩,row1.ts⟩,⟨52,⟨4,16,32,1,2,8,64⟩,row1.ts⟩,⟨56,⟨8,16,32,1,2,4,64⟩,row1.ts⟩,⟨67,⟨1,2,64,4,8,16,32⟩,row1.ts⟩,⟨69,⟨1,4,64,2,8,16,32⟩,row1.ts⟩,⟨70,⟨2,4,64,1,8,16,32⟩,row1.ts⟩,⟨73,⟨1,8,64,2,4,16,32⟩,row1.ts⟩,⟨74,⟨2,8,64,1,4,16,32⟩,row1.ts⟩,⟨76,⟨4,8,64,1,2,16,32⟩,row1.ts⟩,⟨81,⟨1,16,64,2,4,8,32⟩,row1.ts⟩,⟨82,⟨2,16,64,1,4,8,32⟩,row1.ts⟩,⟨84,⟨4,16,64,1,2,8,32⟩,row1.ts⟩,⟨88,⟨8,16,64,1,2,4,32⟩,row1.ts⟩,⟨97,⟨1,32,64,2,4,8,16⟩,row1.ts⟩,⟨98,⟨2,32,64,1,4,8,16⟩,row1.ts⟩,⟨100,⟨4,32,64,1,2,8,16⟩,row1.ts⟩,⟨104,⟨8,32,64,1,2,4,16⟩,row1.ts⟩,⟨112,⟨16,32,64,1,2,4,8⟩,row1.ts⟩]
theorem orbit0 : orbit row0.ts edges0 = true := by decide +kernel
theorem good0 : Good row0.ts := close _ _ valid0 orbit0 (And.intro good1 (And.intro good1 (And.intro good1 (And.intro good1 (And.intro good1 (And.intro good1 (And.intro good1 (And.intro good1 (And.intro good1 (And.intro good1 (And.intro good1 (And.intro good1 (And.intro good1 (And.intro good1 (And.intro good1 (And.intro good1 (And.intro good1 (And.intro good1 (And.intro good1 (And.intro good1 (And.intro good1 (And.intro good1 (And.intro good1 (And.intro good1 (And.intro good1 (And.intro good1 (And.intro good1 (And.intro good1 (And.intro good1 (And.intro good1 (And.intro good1 (And.intro good1 (And.intro good1 (And.intro good1 (And.intro good1 (True.intro))))))))))))))))))))))))))))))))))))
theorem covered : Good [] := good0
end LeapsInBounds.Proofs.QuadTable
