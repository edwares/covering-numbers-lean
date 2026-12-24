module

public import LeapsInBounds.Proofs.CoveringDesignTen.Compact

@[expose] public section
namespace LeapsInBounds.Proofs.CoveringDesignTen
set_option maxRecDepth 10000
set_option Elab.async false
set_option maxHeartbeats 50000000

/-- For each normalized first link, test every possible second link
against all choices of the remaining three blocks. -/
theorem clear0 : passed 35528689742509766 = true := by decide +kernel
theorem clear1 : passed 15649588231796422 = true := by decide +kernel
theorem clear2 : passed 30368918904100544 = true := by decide +kernel
theorem clear3 : passed 30394619931010806 = true := by decide +kernel
theorem clear4 : passed 28494663838045942 = true := by decide +kernel
theorem clear5 : passed 18012433427660852 = true := by decide +kernel
theorem clear6 : passed 15725449240864324 = true := by decide +kernel
theorem clear7 : passed 18012432341369268 = true := by decide +kernel
theorem clear8 : passed 33739881024645056 = true := by decide +kernel
theorem clear9 : passed 35597959037970372 = true := by decide +kernel
theorem clear10 : passed 15725448154571252 = true := by decide +kernel
theorem clear11 : passed 15725454546495476 = true := by decide +kernel
theorem clear12 : passed 15725448154376180 = true := by decide +kernel
theorem clear13 : passed 22505330801869732 = true := by decide +kernel
theorem clear14 : passed 29256625270261748 = true := by decide +kernel
theorem clear15 : passed 31196163215450612 = true := by decide +kernel
theorem clear16 : passed 15303929273513982 = true := by decide +kernel

theorem no_match {x y : Nat} (hx : x ∈ seeds) (hy : y ∈ candidates) :
    screen compact (x &&& y) (2^27720-1) = 0 := by
  have h : passed x = true := by
    simp only [seeds,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact clear0
    · exact clear1
    · exact clear2
    · exact clear3
    · exact clear4
    · exact clear5
    · exact clear6
    · exact clear7
    · exact clear8
    · exact clear9
    · exact clear10
    · exact clear11
    · exact clear12
    · exact clear13
    · exact clear14
    · exact clear15
    · exact clear16
  exact beq_iff_eq.mp (List.all_eq_true.mp h y hy)

end LeapsInBounds.Proofs.CoveringDesignTen
