module
public import LeapsInBounds.Proofs.QuadTable
@[expose] public section
namespace LeapsInBounds.Proofs.QuadTable
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def row0 : Row := ⟨[],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],1,false⟩
theorem valid0 : row0.valid = true := by decide +kernel

def row1 : Row := ⟨[7],0,[(1,-3),(2,-3),(4,-3),(8,-2),(16,-2),(32,-2),(64,-2)],[],[],1,false⟩
theorem valid1 : row1.valid = true := by decide +kernel

def row2 : Row := ⟨[7,11],0,[(1,-5),(2,-5),(4,-4),(8,-4),(16,-3),(32,-3),(64,-3)],[],[],1,false⟩
theorem valid2 : row2.valid = true := by decide +kernel

def row3 : Row := ⟨[7,25],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid3 : row3.valid = true := by decide +kernel

def row4 : Row := ⟨[7,11,13],0,[(1,-4),(2,-3),(4,-3),(8,-3),(16,-2),(32,-2),(64,-2)],[],[],1,false⟩
theorem valid4 : row4.valid = true := by decide +kernel

def row5 : Row := ⟨[7,11,19],0,[(1,-4),(2,-4),(4,-3),(8,-3),(16,-3),(32,-2),(64,-2)],[],[],1,false⟩
theorem valid5 : row5.valid = true := by decide +kernel

def row6 : Row := ⟨[7,11,21],0,[(1,-2),(2,-2),(4,-2),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid6 : row6.valid = true := by decide +kernel

def row7 : Row := ⟨[7,11,28],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid7 : row7.valid = true := by decide +kernel

def row8 : Row := ⟨[7,11,49],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid8 : row8.valid = true := by decide +kernel

def row9 : Row := ⟨[7,25,42],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid9 : row9.valid = true := by decide +kernel

def row10 : Row := ⟨[7,25,97],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid10 : row10.valid = true := by decide +kernel

def row11 : Row := ⟨[7,11,13,14],0,[(1,-2),(2,-2),(4,-2),(8,-2),(16,-1),(32,-1),(64,-1)],[],[],1,false⟩
theorem valid11 : row11.valid = true := by decide +kernel

def row12 : Row := ⟨[7,11,13,19],0,[(1,-7),(2,-6),(4,-5),(8,-5),(16,-4),(32,-3),(64,-3)],[],[],1,false⟩
theorem valid12 : row12.valid = true := by decide +kernel

def row13 : Row := ⟨[7,11,13,22],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid13 : row13.valid = true := by decide +kernel

def row14 : Row := ⟨[7,11,13,49],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid14 : row14.valid = true := by decide +kernel

def row15 : Row := ⟨[7,11,19,28],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid15 : row15.valid = true := by decide +kernel

def row16 : Row := ⟨[7,11,19,35],0,[(1,-3),(2,-3),(4,-2),(8,-2),(16,-2),(32,-2),(64,-1)],[],[],1,false⟩
theorem valid16 : row16.valid = true := by decide +kernel

def row17 : Row := ⟨[7,11,19,37],0,[(1,-2),(2,-2),(4,-2),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid17 : row17.valid = true := by decide +kernel

def row18 : Row := ⟨[7,11,19,97],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid18 : row18.valid = true := by decide +kernel

def row19 : Row := ⟨[7,11,21,25],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid19 : row19.valid = true := by decide +kernel

def row20 : Row := ⟨[7,11,21,26],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid20 : row20.valid = true := by decide +kernel

def row21 : Row := ⟨[7,11,21,38],0,[(1,-2),(2,-2),(4,-2),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid21 : row21.valid = true := by decide +kernel

def row22 : Row := ⟨[7,11,21,41],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid22 : row22.valid = true := by decide +kernel

def row23 : Row := ⟨[7,11,21,44],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid23 : row23.valid = true := by decide +kernel

def row24 : Row := ⟨[7,11,21,97],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid24 : row24.valid = true := by decide +kernel

def row25 : Row := ⟨[7,11,28,44],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid25 : row25.valid = true := by decide +kernel

def row26 : Row := ⟨[7,11,28,49],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid26 : row26.valid = true := by decide +kernel

def row27 : Row := ⟨[7,11,49,81],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid27 : row27.valid = true := by decide +kernel

def row28 : Row := ⟨[7,11,49,82],1,[(1,-640),(2,-640),(4,-384),(8,-384),(16,-512),(32,-512),(64,-512)],[],[],0,false⟩
theorem valid28 : row28.valid = true := by decide +kernel

def row29 : Row := ⟨[7,25,42,52],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid29 : row29.valid = true := by decide +kernel

def row30 : Row := ⟨[7,25,42,76],1,[(1,-320),(2,-320),(4,-320),(8,-384),(16,-256),(32,-256),(64,-256)],[],[],64,false⟩
theorem valid30 : row30.valid = true := by decide +kernel

def row31 : Row := ⟨[7,11,13,14,19],0,[(1,-5),(2,-5),(4,-4),(8,-4),(16,-3),(32,-2),(64,-2)],[],[],1,false⟩
theorem valid31 : row31.valid = true := by decide +kernel

def row32 : Row := ⟨[7,11,13,19,21],0,[(1,-5),(2,-4),(4,-4),(8,-3),(16,-3),(32,-2),(64,-2)],[],[],1,false⟩
theorem valid32 : row32.valid = true := by decide +kernel

def row33 : Row := ⟨[7,11,13,19,22],0,[(1,-3),(2,-3),(4,-2),(8,-2),(16,-2),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid33 : row33.valid = true := by decide +kernel

def row34 : Row := ⟨[7,11,13,19,28],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid34 : row34.valid = true := by decide +kernel

def row35 : Row := ⟨[7,11,13,19,35],0,[(1,-6),(2,-5),(4,-4),(8,-4),(16,-3),(32,-3),(64,-2)],[],[],1,false⟩
theorem valid35 : row35.valid = true := by decide +kernel

def row36 : Row := ⟨[7,11,13,19,37],0,[(1,-2),(2,-2),(4,-2),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid36 : row36.valid = true := by decide +kernel

def row37 : Row := ⟨[7,11,13,19,38],0,[(1,-2),(2,-2),(4,-2),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid37 : row37.valid = true := by decide +kernel

def row38 : Row := ⟨[7,11,13,19,49],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid38 : row38.valid = true := by decide +kernel

def row39 : Row := ⟨[7,11,13,19,97],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid39 : row39.valid = true := by decide +kernel

def row40 : Row := ⟨[7,11,13,22,26],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid40 : row40.valid = true := by decide +kernel

def row41 : Row := ⟨[7,11,13,22,38],0,[(1,-2),(2,-2),(4,-2),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid41 : row41.valid = true := by decide +kernel

def row42 : Row := ⟨[7,11,13,22,42],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid42 : row42.valid = true := by decide +kernel

def row43 : Row := ⟨[7,11,13,22,49],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid43 : row43.valid = true := by decide +kernel

def row44 : Row := ⟨[7,11,13,49,81],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid44 : row44.valid = true := by decide +kernel

def row45 : Row := ⟨[7,11,19,28,37],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid45 : row45.valid = true := by decide +kernel

def row46 : Row := ⟨[7,11,19,35,67],0,[(1,-2),(2,-2),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],1,false⟩
theorem valid46 : row46.valid = true := by decide +kernel

def row47 : Row := ⟨[7,11,19,35,69],0,[(1,-2),(2,-2),(4,-2),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid47 : row47.valid = true := by decide +kernel

def row48 : Row := ⟨[7,11,19,37,41],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid48 : row48.valid = true := by decide +kernel

def row49 : Row := ⟨[7,11,19,37,42],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid49 : row49.valid = true := by decide +kernel

def row50 : Row := ⟨[7,11,19,37,69],0,[(1,-2),(2,-2),(4,-2),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid50 : row50.valid = true := by decide +kernel

def row51 : Row := ⟨[7,11,19,37,70],0,[(1,-2),(2,-2),(4,-2),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid51 : row51.valid = true := by decide +kernel

def row52 : Row := ⟨[7,11,19,37,73],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid52 : row52.valid = true := by decide +kernel

def row53 : Row := ⟨[7,11,19,37,97],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid53 : row53.valid = true := by decide +kernel

def row54 : Row := ⟨[7,11,19,37,98],1,[(1,-640),(2,-768),(4,-640),(8,-384),(16,-384),(32,-512),(64,-512)],[],[],0,false⟩
theorem valid54 : row54.valid = true := by decide +kernel

def row55 : Row := ⟨[7,11,19,97,98],1,[(1,-555),(2,-555),(4,-384),(8,-384),(16,-384),(32,-469),(64,-469)],[],[],42,false⟩
theorem valid55 : row55.valid = true := by decide +kernel

def row56 : Row := ⟨[7,11,21,25,44],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid56 : row56.valid = true := by decide +kernel

def row57 : Row := ⟨[7,11,21,25,97],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid57 : row57.valid = true := by decide +kernel

def row58 : Row := ⟨[7,11,21,26,28],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid58 : row58.valid = true := by decide +kernel

def row59 : Row := ⟨[7,11,21,26,38],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid59 : row59.valid = true := by decide +kernel

def row60 : Row := ⟨[7,11,21,26,44],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid60 : row60.valid = true := by decide +kernel

def row61 : Row := ⟨[7,11,21,26,49],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid61 : row61.valid = true := by decide +kernel

def row62 : Row := ⟨[7,11,21,38,76],1,[(1,-384),(2,-384),(4,-448),(8,-320),(16,-256),(32,-256),(64,-320)],[],[],64,false⟩
theorem valid62 : row62.valid = true := by decide +kernel

def row63 : Row := ⟨[7,11,21,41,49],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid63 : row63.valid = true := by decide +kernel

def row64 : Row := ⟨[7,11,21,41,50],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid64 : row64.valid = true := by decide +kernel

def row65 : Row := ⟨[7,11,21,41,76],1,[(1,-640),(2,-384),(4,-512),(8,-512),(16,-384),(32,-384),(64,-512)],[],[],0,false⟩
theorem valid65 : row65.valid = true := by decide +kernel

def row66 : Row := ⟨[7,11,21,41,81],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid66 : row66.valid = true := by decide +kernel

def row67 : Row := ⟨[7,11,21,44,50],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid67 : row67.valid = true := by decide +kernel

def row68 : Row := ⟨[7,11,21,44,76],1,[(1,-512),(2,-512),(4,-640),(8,-384),(16,-256),(32,-384),(64,-384)],[],[],0,false⟩
theorem valid68 : row68.valid = true := by decide +kernel

def row69 : Row := ⟨[7,11,21,44,97],1,[(1,-640),(2,-384),(4,-512),(8,-512),(16,-384),(32,-512),(64,-384)],[],[],0,false⟩
theorem valid69 : row69.valid = true := by decide +kernel

def row70 : Row := ⟨[7,11,28,44,49],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid70 : row70.valid = true := by decide +kernel

def row71 : Row := ⟨[7,11,28,49,81],1,[(1,-640),(2,-512),(4,-512),(8,-512),(16,-640),(32,-384),(64,-384)],[],[],0,false⟩
theorem valid71 : row71.valid = true := by decide +kernel

def row72 : Row := ⟨[7,11,28,49,82],1,[(1,-384),(2,-384),(4,-384),(8,-384),(16,-512),(32,-256),(64,-256)],[],[],0,false⟩
theorem valid72 : row72.valid = true := by decide +kernel

def row73 : Row := ⟨[7,25,42,52,76],1,[(1,-384),(2,-384),(4,-512),(8,-512),(16,-384),(32,-384),(64,-256)],[],[],0,false⟩
theorem valid73 : row73.valid = true := by decide +kernel

def row74 : Row := ⟨[7,11,13,14,19,21],0,[(1,-6),(2,-5),(4,-5),(8,-4),(16,-3),(32,-2),(64,-2)],[],[],1,false⟩
theorem valid74 : row74.valid = true := by decide +kernel

def row75 : Row := ⟨[7,11,13,14,19,28],0,[(1,-1),(2,-1),(4,-1),(8,-1)],[],[],0,false⟩
theorem valid75 : row75.valid = true := by decide +kernel

def row76 : Row := ⟨[7,11,13,14,19,35],0,[(1,-4),(2,-4),(4,-3),(8,-3),(16,-2),(32,-2),(64,-1)],[],[],1,false⟩
theorem valid76 : row76.valid = true := by decide +kernel

def row77 : Row := ⟨[7,11,13,14,19,37],0,[(1,-1),(2,-1),(4,-1),(8,-1)],[],[],0,false⟩
theorem valid77 : row77.valid = true := by decide +kernel

def row78 : Row := ⟨[7,11,13,19,21,25],0,[(1,-3),(2,-2),(4,-2),(8,-2),(16,-2),(32,-1),(64,-1)],[],[],1,false⟩
theorem valid78 : row78.valid = true := by decide +kernel

def row79 : Row := ⟨[7,11,13,19,21,26],0,[(1,-3),(2,-3),(4,-2),(8,-2),(16,-2),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid79 : row79.valid = true := by decide +kernel

def row80 : Row := ⟨[7,11,13,19,21,35],0,[(1,-7),(2,-6),(4,-5),(8,-4),(16,-4),(32,-3),(64,-2)],[],[],1,false⟩
theorem valid80 : row80.valid = true := by decide +kernel

def row81 : Row := ⟨[7,11,13,19,21,38],0,[(1,-2),(2,-2),(4,-2),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid81 : row81.valid = true := by decide +kernel

def row82 : Row := ⟨[7,11,13,19,21,41],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid82 : row82.valid = true := by decide +kernel

def row83 : Row := ⟨[7,11,13,19,21,97],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid83 : row83.valid = true := by decide +kernel

def row84 : Row := ⟨[7,11,13,19,22,28],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid84 : row84.valid = true := by decide +kernel

def row85 : Row := ⟨[7,11,13,19,22,35],0,[(1,-2),(2,-2),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid85 : row85.valid = true := by decide +kernel

def row86 : Row := ⟨[7,11,13,19,22,37],0,[(1,-2),(2,-2),(4,-2),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid86 : row86.valid = true := by decide +kernel

def row87 : Row := ⟨[7,11,13,19,22,42],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid87 : row87.valid = true := by decide +kernel

def row88 : Row := ⟨[7,11,13,19,28,37],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid88 : row88.valid = true := by decide +kernel

def row89 : Row := ⟨[7,11,13,19,28,38],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid89 : row89.valid = true := by decide +kernel

def row90 : Row := ⟨[7,11,13,19,28,49],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid90 : row90.valid = true := by decide +kernel

def row91 : Row := ⟨[7,11,13,19,35,49],0,[(1,-2),(2,-2),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid91 : row91.valid = true := by decide +kernel

def row92 : Row := ⟨[7,11,13,19,35,67],0,[(1,-5),(2,-4),(4,-3),(8,-3),(16,-2),(32,-2),(64,-2)],[],[],1,false⟩
theorem valid92 : row92.valid = true := by decide +kernel

def row93 : Row := ⟨[7,11,13,19,35,69],0,[(1,-2),(2,-2),(4,-2),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid93 : row93.valid = true := by decide +kernel

def row94 : Row := ⟨[7,11,13,19,35,70],0,[(1,-2),(2,-2),(4,-2),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid94 : row94.valid = true := by decide +kernel

def row95 : Row := ⟨[7,11,13,19,35,81],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid95 : row95.valid = true := by decide +kernel

def row96 : Row := ⟨[7,11,13,19,37,49],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid96 : row96.valid = true := by decide +kernel

def row97 : Row := ⟨[7,11,13,19,37,70],0,[(1,-2),(2,-2),(4,-2),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid97 : row97.valid = true := by decide +kernel

def row98 : Row := ⟨[7,11,13,19,37,73],0,[(1,-3),(2,-2),(4,-2),(8,-2),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid98 : row98.valid = true := by decide +kernel

def row99 : Row := ⟨[7,11,13,19,37,81],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid99 : row99.valid = true := by decide +kernel

def row100 : Row := ⟨[7,11,13,19,38,42],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid100 : row100.valid = true := by decide +kernel

def row101 : Row := ⟨[7,11,13,19,38,49],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid101 : row101.valid = true := by decide +kernel

def row102 : Row := ⟨[7,11,13,19,38,70],0,[(1,-2),(2,-2),(4,-2),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid102 : row102.valid = true := by decide +kernel

def row103 : Row := ⟨[7,11,13,19,38,74],1,[(1,-448),(2,-512),(4,-384),(8,-384),(16,-256),(32,-320),(64,-320)],[],[],64,false⟩
theorem valid103 : row103.valid = true := by decide +kernel

def row104 : Row := ⟨[7,11,13,19,38,97],1,[(1,-768),(2,-640),(4,-640),(8,-384),(16,-384),(32,-512),(64,-512)],[],[],0,false⟩
theorem valid104 : row104.valid = true := by decide +kernel

def row105 : Row := ⟨[7,11,13,19,49,81],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid105 : row105.valid = true := by decide +kernel

def row106 : Row := ⟨[7,11,13,19,49,97],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid106 : row106.valid = true := by decide +kernel

def row107 : Row := ⟨[7,11,13,22,26,28],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid107 : row107.valid = true := by decide +kernel

def row108 : Row := ⟨[7,11,13,22,26,38],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid108 : row108.valid = true := by decide +kernel

def row109 : Row := ⟨[7,11,13,22,26,44],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid109 : row109.valid = true := by decide +kernel

def row110 : Row := ⟨[7,11,13,22,26,49],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid110 : row110.valid = true := by decide +kernel

def row111 : Row := ⟨[7,11,13,22,38,49],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid111 : row111.valid = true := by decide +kernel

def row112 : Row := ⟨[7,11,13,22,38,70],0,[(1,-2),(2,-2),(4,-2),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid112 : row112.valid = true := by decide +kernel

def row113 : Row := ⟨[7,11,13,22,38,74],1,[(1,-640),(2,-768),(4,-512),(8,-512),(16,-384),(32,-384),(64,-384)],[],[],0,false⟩
theorem valid113 : row113.valid = true := by decide +kernel

def row114 : Row := ⟨[7,11,13,22,42,49],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid114 : row114.valid = true := by decide +kernel

def row115 : Row := ⟨[7,11,13,22,42,76],1,[(1,-384),(2,-384),(4,-384),(8,-384),(16,-256),(32,-256),(64,-256)],[],[],0,false⟩
theorem valid115 : row115.valid = true := by decide +kernel

def row116 : Row := ⟨[7,11,13,22,49,81],1,[(1,-640),(2,-512),(4,-512),(8,-256),(16,-384),(32,-384),(64,-384)],[],[],0,false⟩
theorem valid116 : row116.valid = true := by decide +kernel

def row117 : Row := ⟨[7,11,13,49,81,97],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid117 : row117.valid = true := by decide +kernel

def row118 : Row := ⟨[7,11,19,28,37,41],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid118 : row118.valid = true := by decide +kernel

def row119 : Row := ⟨[7,11,19,28,37,42],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid119 : row119.valid = true := by decide +kernel

def row120 : Row := ⟨[7,11,19,28,37,69],1,[(1,-640),(2,-640),(4,-768),(8,-512),(16,-512),(32,-384),(64,-384)],[],[],0,false⟩
theorem valid120 : row120.valid = true := by decide +kernel

def row121 : Row := ⟨[7,11,19,28,37,70],1,[(1,-469),(2,-469),(4,-555),(8,-384),(16,-384),(32,-299),(64,-299)],[],[],41,false⟩
theorem valid121 : row121.valid = true := by decide +kernel

def row122 : Row := ⟨[7,11,19,28,37,73],1,[(1,-512),(2,-384),(4,-384),(8,-384),(16,-384),(32,-256),(64,-256)],[],[],0,false⟩
theorem valid122 : row122.valid = true := by decide +kernel

def row123 : Row := ⟨[7,11,19,35,69,73],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid123 : row123.valid = true := by decide +kernel

def row124 : Row := ⟨[7,11,19,35,69,74],1,[(1,-768),(2,-768),(4,-640),(8,-640),(16,-384),(32,-384),(64,-512)],[],[],0,false⟩
theorem valid124 : row124.valid = true := by decide +kernel

def row125 : Row := ⟨[7,11,19,37,41,49],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid125 : row125.valid = true := by decide +kernel

def row126 : Row := ⟨[7,11,19,37,41,50],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid126 : row126.valid = true := by decide +kernel

def row127 : Row := ⟨[7,11,19,37,41,69],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid127 : row127.valid = true := by decide +kernel

def row128 : Row := ⟨[7,11,19,37,41,81],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid128 : row128.valid = true := by decide +kernel

def row129 : Row := ⟨[7,11,19,37,41,97],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid129 : row129.valid = true := by decide +kernel

def row130 : Row := ⟨[7,11,19,37,41,98],1,[(1,-512),(2,-512),(4,-384),(8,-384),(16,-256),(32,-384),(64,-384)],[],[],0,false⟩
theorem valid130 : row130.valid = true := by decide +kernel

def row131 : Row := ⟨[7,11,19,37,42,70],1,[(1,-469),(2,-555),(4,-469),(8,-384),(16,-299),(32,-384),(64,-299)],[],[],41,false⟩
theorem valid131 : row131.valid = true := by decide +kernel

def row132 : Row := ⟨[7,11,19,37,42,97],1,[(1,-640),(2,-512),(4,-384),(8,-512),(16,-256),(32,-384),(64,-384)],[],[],0,false⟩
theorem valid132 : row132.valid = true := by decide +kernel

def row133 : Row := ⟨[7,11,19,37,70,97],1,[(1,-768),(2,-640),(4,-640),(8,-384),(16,-384),(32,-512),(64,-512)],[],[],0,false⟩
theorem valid133 : row133.valid = true := by decide +kernel

def row134 : Row := ⟨[7,11,19,37,73,97],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid134 : row134.valid = true := by decide +kernel

def row135 : Row := ⟨[7,11,19,37,73,98],1,[(1,-512),(2,-512),(4,-384),(8,-384),(16,-256),(32,-384),(64,-384)],[],[],0,false⟩
theorem valid135 : row135.valid = true := by decide +kernel

def row136 : Row := ⟨[7,11,19,37,97,98],1,[(1,-640),(2,-640),(4,-512),(8,-384),(16,-384),(32,-512),(64,-512)],[],[],0,false⟩
theorem valid136 : row136.valid = true := by decide +kernel

def row137 : Row := ⟨[7,11,21,25,44,50],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid137 : row137.valid = true := by decide +kernel

def row138 : Row := ⟨[7,11,21,25,44,76],1,[(1,-512),(2,-512),(4,-640),(8,-640),(16,-512),(32,-384),(64,-384)],[],[],0,false⟩
theorem valid138 : row138.valid = true := by decide +kernel

def row139 : Row := ⟨[7,11,21,25,44,97],1,[(1,-640),(2,-384),(4,-512),(8,-512),(16,-384),(32,-512),(64,-384)],[],[],0,false⟩
theorem valid139 : row139.valid = true := by decide +kernel

def row140 : Row := ⟨[7,11,21,26,28,38],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid140 : row140.valid = true := by decide +kernel

def row141 : Row := ⟨[7,11,21,26,38,41],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid141 : row141.valid = true := by decide +kernel

def row142 : Row := ⟨[7,11,21,26,38,44],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid142 : row142.valid = true := by decide +kernel

def row143 : Row := ⟨[7,11,21,26,38,50],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid143 : row143.valid = true := by decide +kernel

def row144 : Row := ⟨[7,11,21,26,38,76],1,[(1,-384),(2,-384),(4,-512),(8,-384),(16,-384),(32,-256),(64,-256)],[],[],0,false⟩
theorem valid144 : row144.valid = true := by decide +kernel

def row145 : Row := ⟨[7,11,21,26,38,82],1,[(1,-512),(2,-640),(4,-512),(8,-384),(16,-384),(32,-256),(64,-384)],[],[],0,false⟩
theorem valid145 : row145.valid = true := by decide +kernel

def row146 : Row := ⟨[7,11,21,26,44,49],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid146 : row146.valid = true := by decide +kernel

def row147 : Row := ⟨[7,11,21,26,44,76],1,[(1,-512),(2,-512),(4,-640),(8,-640),(16,-512),(32,-384),(64,-384)],[],[],0,false⟩
theorem valid147 : row147.valid = true := by decide +kernel

def row148 : Row := ⟨[7,11,21,26,49,50],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid148 : row148.valid = true := by decide +kernel

def row149 : Row := ⟨[7,11,21,26,49,82],1,[(1,-384),(2,-384),(4,-384),(8,-384),(16,-512),(32,-256),(64,-256)],[],[],0,false⟩
theorem valid149 : row149.valid = true := by decide +kernel

def row150 : Row := ⟨[7,11,21,38,76,82],1,[(1,-384),(2,-512),(4,-512),(8,-384),(16,-384),(32,-256),(64,-384)],[],[],0,false⟩
theorem valid150 : row150.valid = true := by decide +kernel

def row151 : Row := ⟨[7,11,21,41,50,81],1,[(1,-640),(2,-512),(4,-384),(8,-384),(16,-512),(32,-512),(64,-384)],[],[],0,false⟩
theorem valid151 : row151.valid = true := by decide +kernel

def row152 : Row := ⟨[7,11,21,41,81,97],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid152 : row152.valid = true := by decide +kernel

def row153 : Row := ⟨[7,11,21,44,50,97],1,[(1,-512),(2,-384),(4,-384),(8,-384),(16,-384),(32,-512),(64,-256)],[],[],0,false⟩
theorem valid153 : row153.valid = true := by decide +kernel

def row154 : Row := ⟨[7,11,21,44,76,97],1,[(1,-512),(2,-384),(4,-512),(8,-384),(16,-256),(32,-384),(64,-384)],[],[],0,false⟩
theorem valid154 : row154.valid = true := by decide +kernel

def row155 : Row := ⟨[7,11,28,44,49,50],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid155 : row155.valid = true := by decide +kernel

def row156 : Row := ⟨[7,25,42,52,76,82],1,[(1,-256),(2,-384),(4,-384),(8,-384),(16,-384),(32,-256),(64,-256)],[],[],0,false⟩
theorem valid156 : row156.valid = true := by decide +kernel

def row157 : Row := ⟨[7,11,13,14,19,21,22],0,[(1,-3),(2,-3),(4,-3),(8,-2),(16,-2),(32,-1),(64,-1)],[],[],1,false⟩
theorem valid157 : row157.valid = true := by decide +kernel

def row158 : Row := ⟨[7,11,13,14,19,21,25],0,[(1,-4),(2,-3),(4,-3),(8,-3),(16,-2),(32,-1),(64,-1)],[],[],1,false⟩
theorem valid158 : row158.valid = true := by decide +kernel

def row159 : Row := ⟨[7,11,13,14,19,21,26],0,[(1,-1),(2,-1),(4,-1),(8,-1)],[],[],0,false⟩
theorem valid159 : row159.valid = true := by decide +kernel

def row160 : Row := ⟨[7,11,13,14,19,21,35],0,[(1,-8),(2,-7),(4,-6),(8,-5),(16,-4),(32,-3),(64,-2)],[],[],1,false⟩
theorem valid160 : row160.valid = true := by decide +kernel

def row161 : Row := ⟨[7,11,13,14,19,21,38],0,[(1,-1),(2,-1),(4,-1),(8,-1)],[],[],0,false⟩
theorem valid161 : row161.valid = true := by decide +kernel

def row162 : Row := ⟨[7,11,13,14,19,21,41],0,[(1,-1),(2,-1),(4,-1),(8,-1)],[],[],0,false⟩
theorem valid162 : row162.valid = true := by decide +kernel

def row163 : Row := ⟨[7,11,13,14,19,28,37],0,[(1,-1),(2,-1),(4,-1),(8,-1)],[],[],0,false⟩
theorem valid163 : row163.valid = true := by decide +kernel

def row164 : Row := ⟨[7,11,13,14,19,35,67],0,[(1,-3),(2,-3),(4,-2),(8,-2),(16,-1),(32,-1),(64,-1)],[],[],1,false⟩
theorem valid164 : row164.valid = true := by decide +kernel

def row165 : Row := ⟨[7,11,13,14,19,35,69],0,[(1,-1),(2,-1),(4,-1),(8,-1)],[],[],0,false⟩
theorem valid165 : row165.valid = true := by decide +kernel

def row166 : Row := ⟨[7,11,13,14,19,37,70],0,[(1,-1),(2,-1),(4,-1),(8,-1)],[],[],0,false⟩
theorem valid166 : row166.valid = true := by decide +kernel

def row167 : Row := ⟨[7,11,13,14,19,37,73],0,[(1,-1),(2,-1),(4,-1),(8,-1)],[],[],0,false⟩
theorem valid167 : row167.valid = true := by decide +kernel

def row168 : Row := ⟨[7,11,13,19,21,25,35],0,[(1,-5),(2,-4),(4,-3),(8,-3),(16,-3),(32,-2),(64,-1)],[],[],1,false⟩
theorem valid168 : row168.valid = true := by decide +kernel

def row169 : Row := ⟨[7,11,13,19,21,25,97],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid169 : row169.valid = true := by decide +kernel

def row170 : Row := ⟨[7,11,13,19,21,26,28],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid170 : row170.valid = true := by decide +kernel

def row171 : Row := ⟨[7,11,13,19,21,26,35],0,[(1,-2),(2,-2),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid171 : row171.valid = true := by decide +kernel

def row172 : Row := ⟨[7,11,13,19,21,26,38],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid172 : row172.valid = true := by decide +kernel

def row173 : Row := ⟨[7,11,13,19,21,26,41],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid173 : row173.valid = true := by decide +kernel

def row174 : Row := ⟨[7,11,13,19,21,35,37],0,[(1,-4),(2,-3),(4,-3),(8,-2),(16,-2),(32,-2),(64,-1)],[],[],1,false⟩
theorem valid174 : row174.valid = true := by decide +kernel

def row175 : Row := ⟨[7,11,13,19,21,35,38],0,[(1,-2),(2,-2),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid175 : row175.valid = true := by decide +kernel

def row176 : Row := ⟨[7,11,13,19,21,35,41],0,[(1,-2),(2,-2),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid176 : row176.valid = true := by decide +kernel

def row177 : Row := ⟨[7,11,13,19,21,35,67],0,[(1,-6),(2,-5),(4,-4),(8,-3),(16,-3),(32,-2),(64,-2)],[],[],1,false⟩
theorem valid177 : row177.valid = true := by decide +kernel

def row178 : Row := ⟨[7,11,13,19,21,35,69],0,[(1,-4),(2,-3),(4,-3),(8,-2),(16,-2),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid178 : row178.valid = true := by decide +kernel

def row179 : Row := ⟨[7,11,13,19,21,35,70],0,[(1,-2),(2,-2),(4,-2),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid179 : row179.valid = true := by decide +kernel

def row180 : Row := ⟨[7,11,13,19,21,35,73],0,[(1,-3),(2,-2),(4,-2),(8,-2),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid180 : row180.valid = true := by decide +kernel

def row181 : Row := ⟨[7,11,13,19,21,35,97],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid181 : row181.valid = true := by decide +kernel

def row182 : Row := ⟨[7,11,13,19,21,38,41],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid182 : row182.valid = true := by decide +kernel

def row183 : Row := ⟨[7,11,13,19,21,38,70],0,[(1,-2),(2,-2),(4,-2),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid183 : row183.valid = true := by decide +kernel

def row184 : Row := ⟨[7,11,13,19,21,38,97],1,[(1,-768),(2,-640),(4,-640),(8,-384),(16,-384),(32,-512),(64,-512)],[],[],0,false⟩
theorem valid184 : row184.valid = true := by decide +kernel

def row185 : Row := ⟨[7,11,13,19,21,41,49],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid185 : row185.valid = true := by decide +kernel

def row186 : Row := ⟨[7,11,13,19,21,41,73],0,[(1,-3),(2,-2),(4,-2),(8,-2),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid186 : row186.valid = true := by decide +kernel

def row187 : Row := ⟨[7,11,13,19,21,41,81],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid187 : row187.valid = true := by decide +kernel

def row188 : Row := ⟨[7,11,13,19,21,41,97],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid188 : row188.valid = true := by decide +kernel

def row189 : Row := ⟨[7,11,13,19,22,28,37],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid189 : row189.valid = true := by decide +kernel

def row190 : Row := ⟨[7,11,13,19,22,28,42],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid190 : row190.valid = true := by decide +kernel

def row191 : Row := ⟨[7,11,13,19,22,35,42],0,[(1,-2),(2,-2),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid191 : row191.valid = true := by decide +kernel

def row192 : Row := ⟨[7,11,13,19,22,35,67],0,[(1,-2),(2,-2),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid192 : row192.valid = true := by decide +kernel

def row193 : Row := ⟨[7,11,13,19,22,35,69],0,[(1,-2),(2,-2),(4,-2),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid193 : row193.valid = true := by decide +kernel

def row194 : Row := ⟨[7,11,13,19,22,35,74],1,[(1,-512),(2,-576),(4,-384),(8,-448),(16,-384),(32,-256),(64,-320)],[],[],64,false⟩
theorem valid194 : row194.valid = true := by decide +kernel

def row195 : Row := ⟨[7,11,13,19,22,37,38],0,[(1,-2),(2,-2),(4,-2),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid195 : row195.valid = true := by decide +kernel

def row196 : Row := ⟨[7,11,13,19,22,37,42],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid196 : row196.valid = true := by decide +kernel

def row197 : Row := ⟨[7,11,13,19,22,37,49],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid197 : row197.valid = true := by decide +kernel

def row198 : Row := ⟨[7,11,13,19,22,37,69],0,[(1,-2),(2,-2),(4,-2),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid198 : row198.valid = true := by decide +kernel

def row199 : Row := ⟨[7,11,13,19,22,37,70],0,[(1,-2),(2,-2),(4,-2),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid199 : row199.valid = true := by decide +kernel

def row200 : Row := ⟨[7,11,13,19,22,37,81],1,[(1,-768),(2,-640),(4,-512),(8,-384),(16,-512),(32,-384),(64,-384)],[],[],0,false⟩
theorem valid200 : row200.valid = true := by decide +kernel

def row201 : Row := ⟨[7,11,13,19,22,42,49],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid201 : row201.valid = true := by decide +kernel

def row202 : Row := ⟨[7,11,13,19,22,42,74],1,[(1,-768),(2,-896),(4,-512),(8,-640),(16,-512),(32,-384),(64,-384)],[],[],0,false⟩
theorem valid202 : row202.valid = true := by decide +kernel

def row203 : Row := ⟨[7,11,13,19,28,37,42],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid203 : row203.valid = true := by decide +kernel

def row204 : Row := ⟨[7,11,13,19,28,37,49],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid204 : row204.valid = true := by decide +kernel

def row205 : Row := ⟨[7,11,13,19,28,37,69],1,[(1,-896),(2,-640),(4,-768),(8,-768),(16,-512),(32,-384),(64,-384)],[],[],0,false⟩
theorem valid205 : row205.valid = true := by decide +kernel

def row206 : Row := ⟨[7,11,13,19,28,37,70],1,[(1,-469),(2,-427),(4,-512),(8,-384),(16,-341),(32,-256),(64,-299)],[],[],42,false⟩
theorem valid206 : row206.valid = true := by decide +kernel

def row207 : Row := ⟨[7,11,13,19,28,37,73],1,[(1,-512),(2,-384),(4,-448),(8,-448),(16,-320),(32,-256),(64,-256)],[],[],64,false⟩
theorem valid207 : row207.valid = true := by decide +kernel

def row208 : Row := ⟨[7,11,13,19,28,37,81],1,[(1,-640),(2,-384),(4,-512),(8,-512),(16,-384),(32,-256),(64,-384)],[],[],0,false⟩
theorem valid208 : row208.valid = true := by decide +kernel

def row209 : Row := ⟨[7,11,13,19,28,38,42],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid209 : row209.valid = true := by decide +kernel

def row210 : Row := ⟨[7,11,13,19,28,38,49],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid210 : row210.valid = true := by decide +kernel

def row211 : Row := ⟨[7,11,13,19,28,38,70],1,[(1,-640),(2,-640),(4,-768),(8,-512),(16,-512),(32,-384),(64,-384)],[],[],0,false⟩
theorem valid211 : row211.valid = true := by decide +kernel

def row212 : Row := ⟨[7,11,13,19,28,38,74],1,[(1,-384),(2,-512),(4,-384),(8,-384),(16,-384),(32,-256),(64,-256)],[],[],0,false⟩
theorem valid212 : row212.valid = true := by decide +kernel

def row213 : Row := ⟨[7,11,13,19,28,49,81],1,[(1,-640),(2,-512),(4,-512),(8,-512),(16,-640),(32,-384),(64,-384)],[],[],0,false⟩
theorem valid213 : row213.valid = true := by decide +kernel

def row214 : Row := ⟨[7,11,13,19,35,49,67],0,[(1,-2),(2,-2),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid214 : row214.valid = true := by decide +kernel

def row215 : Row := ⟨[7,11,13,19,35,49,69],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid215 : row215.valid = true := by decide +kernel

def row216 : Row := ⟨[7,11,13,19,35,69,81],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid216 : row216.valid = true := by decide +kernel

def row217 : Row := ⟨[7,11,13,19,35,70,74],1,[(1,-640),(2,-725),(4,-555),(8,-555),(16,-384),(32,-384),(64,-469)],[],[],42,false⟩
theorem valid217 : row217.valid = true := by decide +kernel

def row218 : Row := ⟨[7,11,13,19,35,70,81],1,[(1,-640),(2,-640),(4,-512),(8,-384),(16,-512),(32,-256),(64,-384)],[],[],0,false⟩
theorem valid218 : row218.valid = true := by decide +kernel

def row219 : Row := ⟨[7,11,13,19,35,81,97],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid219 : row219.valid = true := by decide +kernel

def row220 : Row := ⟨[7,11,13,19,37,49,73],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid220 : row220.valid = true := by decide +kernel

def row221 : Row := ⟨[7,11,13,19,37,49,81],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid221 : row221.valid = true := by decide +kernel

def row222 : Row := ⟨[7,11,13,19,37,70,81],1,[(1,-768),(2,-640),(4,-640),(8,-384),(16,-512),(32,-384),(64,-512)],[],[],0,false⟩
theorem valid222 : row222.valid = true := by decide +kernel

def row223 : Row := ⟨[7,11,13,19,37,81,97],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid223 : row223.valid = true := by decide +kernel

def row224 : Row := ⟨[7,11,13,19,38,42,49],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid224 : row224.valid = true := by decide +kernel

def row225 : Row := ⟨[7,11,13,19,38,42,70],1,[(1,-555),(2,-640),(4,-469),(8,-469),(16,-299),(32,-384),(64,-384)],[],[],42,false⟩
theorem valid225 : row225.valid = true := by decide +kernel

def row226 : Row := ⟨[7,11,13,19,38,42,97],1,[(1,-512),(2,-384),(4,-384),(8,-384),(16,-256),(32,-384),(64,-256)],[],[],0,false⟩
theorem valid226 : row226.valid = true := by decide +kernel

def row227 : Row := ⟨[7,11,13,19,38,49,97],1,[(1,-640),(2,-512),(4,-512),(8,-256),(16,-384),(32,-384),(64,-384)],[],[],0,false⟩
theorem valid227 : row227.valid = true := by decide +kernel

def row228 : Row := ⟨[7,11,13,19,38,70,97],1,[(1,-768),(2,-640),(4,-640),(8,-384),(16,-384),(32,-512),(64,-512)],[],[],0,false⟩
theorem valid228 : row228.valid = true := by decide +kernel

def row229 : Row := ⟨[7,11,13,19,38,74,97],1,[(1,-512),(2,-512),(4,-384),(8,-384),(16,-256),(32,-384),(64,-384)],[],[],0,false⟩
theorem valid229 : row229.valid = true := by decide +kernel

def row230 : Row := ⟨[7,11,13,19,49,81,97],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid230 : row230.valid = true := by decide +kernel

def row231 : Row := ⟨[7,11,13,22,26,28,38],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid231 : row231.valid = true := by decide +kernel

def row232 : Row := ⟨[7,11,13,22,26,28,49],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid232 : row232.valid = true := by decide +kernel

def row233 : Row := ⟨[7,11,13,22,26,38,42],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid233 : row233.valid = true := by decide +kernel

def row234 : Row := ⟨[7,11,13,22,26,38,44],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid234 : row234.valid = true := by decide +kernel

def row235 : Row := ⟨[7,11,13,22,26,38,49],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid235 : row235.valid = true := by decide +kernel

def row236 : Row := ⟨[7,11,13,22,26,38,70],1,[(1,-640),(2,-768),(4,-768),(8,-512),(16,-640),(32,-384),(64,-384)],[],[],0,false⟩
theorem valid236 : row236.valid = true := by decide +kernel

def row237 : Row := ⟨[7,11,13,22,26,38,74],1,[(1,-640),(2,-768),(4,-512),(8,-512),(16,-384),(32,-384),(64,-384)],[],[],0,false⟩
theorem valid237 : row237.valid = true := by decide +kernel

def row238 : Row := ⟨[7,11,13,22,26,38,76],1,[(1,-384),(2,-384),(4,-512),(8,-384),(16,-384),(32,-256),(64,-256)],[],[],0,false⟩
theorem valid238 : row238.valid = true := by decide +kernel

def row239 : Row := ⟨[7,11,13,22,26,44,49],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid239 : row239.valid = true := by decide +kernel

def row240 : Row := ⟨[7,11,13,22,26,44,76],1,[(1,-512),(2,-512),(4,-640),(8,-640),(16,-512),(32,-384),(64,-384)],[],[],0,false⟩
theorem valid240 : row240.valid = true := by decide +kernel

def row241 : Row := ⟨[7,11,13,22,26,49,81],1,[(1,-640),(2,-512),(4,-512),(8,-512),(16,-640),(32,-384),(64,-384)],[],[],0,false⟩
theorem valid241 : row241.valid = true := by decide +kernel

def row242 : Row := ⟨[7,11,19,28,37,41,49],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid242 : row242.valid = true := by decide +kernel

def row243 : Row := ⟨[7,11,19,28,37,41,50],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid243 : row243.valid = true := by decide +kernel

def row244 : Row := ⟨[7,11,19,28,37,41,69],1,[(1,-512),(2,-384),(4,-512),(8,-384),(16,-384),(32,-384),(64,-256)],[],[],0,false⟩
theorem valid244 : row244.valid = true := by decide +kernel

def row245 : Row := ⟨[7,11,19,28,37,41,81],1,[(1,-512),(2,-384),(4,-384),(8,-384),(16,-384),(32,-256),(64,-256)],[],[],0,false⟩
theorem valid245 : row245.valid = true := by decide +kernel

def row246 : Row := ⟨[7,11,19,28,37,42,70],1,[(1,-384),(2,-512),(4,-512),(8,-384),(16,-384),(32,-384),(64,-256)],[],[],0,false⟩
theorem valid246 : row246.valid = true := by decide +kernel

def row247 : Row := ⟨[7,11,19,35,69,73,81],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid247 : row247.valid = true := by decide +kernel

def row248 : Row := ⟨[7,11,19,35,69,73,82],1,[(1,-640),(2,-512),(4,-384),(8,-384),(16,-512),(32,-256),(64,-384)],[],[],0,false⟩
theorem valid248 : row248.valid = true := by decide +kernel

def row249 : Row := ⟨[7,11,19,37,41,49,69],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid249 : row249.valid = true := by decide +kernel

def row250 : Row := ⟨[7,11,19,37,41,49,98],1,[(1,-640),(2,-512),(4,-384),(8,-384),(16,-384),(32,-512),(64,-512)],[],[],0,false⟩
theorem valid250 : row250.valid = true := by decide +kernel

def row251 : Row := ⟨[7,11,19,37,41,50,81],1,[(1,-640),(2,-512),(4,-384),(8,-384),(16,-512),(32,-384),(64,-256)],[],[],0,false⟩
theorem valid251 : row251.valid = true := by decide +kernel

def row252 : Row := ⟨[7,11,19,37,41,50,97],1,[(1,-640),(2,-512),(4,-384),(8,-384),(16,-512),(32,-512),(64,-384)],[],[],0,false⟩
theorem valid252 : row252.valid = true := by decide +kernel

def row253 : Row := ⟨[7,11,19,37,41,50,98],1,[(1,-384),(2,-512),(4,-384),(8,-384),(16,-384),(32,-512),(64,-256)],[],[],0,false⟩
theorem valid253 : row253.valid = true := by decide +kernel

def row254 : Row := ⟨[7,11,19,37,41,69,81],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid254 : row254.valid = true := by decide +kernel

def row255 : Row := ⟨[7,11,19,37,41,81,97],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid255 : row255.valid = true := by decide +kernel

def row256 : Row := ⟨[7,11,19,37,41,81,98],1,[(1,-640),(2,-512),(4,-384),(8,-384),(16,-384),(32,-512),(64,-512)],[],[],0,false⟩
theorem valid256 : row256.valid = true := by decide +kernel

def row257 : Row := ⟨[7,11,19,37,42,70,73],1,[(1,-640),(2,-640),(4,-512),(8,-512),(16,-256),(32,-384),(64,-384)],[],[],0,false⟩
theorem valid257 : row257.valid = true := by decide +kernel

def row258 : Row := ⟨[7,11,19,37,42,70,97],1,[(1,-512),(2,-512),(4,-384),(8,-384),(16,-256),(32,-384),(64,-384)],[],[],0,false⟩
theorem valid258 : row258.valid = true := by decide +kernel

def row259 : Row := ⟨[7,11,19,37,42,70,98],1,[(1,-512),(2,-640),(4,-512),(8,-384),(16,-256),(32,-384),(64,-384)],[],[],0,false⟩
theorem valid259 : row259.valid = true := by decide +kernel

def row260 : Row := ⟨[7,11,19,37,42,97,98],1,[(1,-512),(2,-512),(4,-384),(8,-384),(16,-256),(32,-384),(64,-384)],[],[],0,false⟩
theorem valid260 : row260.valid = true := by decide +kernel

def row261 : Row := ⟨[7,11,19,37,70,97,98],1,[(1,-640),(2,-640),(4,-512),(8,-384),(16,-384),(32,-512),(64,-512)],[],[],0,false⟩
theorem valid261 : row261.valid = true := by decide +kernel

def row262 : Row := ⟨[7,11,19,37,73,97,98],1,[(1,-640),(2,-512),(4,-384),(8,-384),(16,-384),(32,-512),(64,-512)],[],[],0,false⟩
theorem valid262 : row262.valid = true := by decide +kernel

def row263 : Row := ⟨[7,11,21,25,44,50,97],1,[(1,-512),(2,-384),(4,-384),(8,-384),(16,-384),(32,-512),(64,-256)],[],[],0,false⟩
theorem valid263 : row263.valid = true := by decide +kernel

def row264 : Row := ⟨[7,11,21,25,44,76,97],10000,[(1,-7267257),(2,-3840000),(4,-6134513),(8,-6134513),(16,-3840000),(32,-4707257),(64,-4707257)],[(7,[(8,10000)]),(11,[(8,10000)]),(21,[(8,10000)]),(25,[(8,10000)]),(44,[(8,1150),(9,8850)]),(76,[(8,1150),(9,8850)]),(97,[(10,10000)])],[(114,44602)],-211745,false⟩
theorem valid264 : row264.valid = true := by decide +kernel

def row265 : Row := ⟨[7,11,21,26,28,38,41],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid265 : row265.valid = true := by decide +kernel

def row266 : Row := ⟨[7,11,21,26,28,38,44],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid266 : row266.valid = true := by decide +kernel

def row267 : Row := ⟨[7,11,21,26,28,38,76],1,[(1,-384),(2,-384),(4,-512),(8,-384),(16,-384),(32,-256),(64,-256)],[],[],0,false⟩
theorem valid267 : row267.valid = true := by decide +kernel

def row268 : Row := ⟨[7,11,21,26,38,41,49],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid268 : row268.valid = true := by decide +kernel

def row269 : Row := ⟨[7,11,21,26,38,41,76],1,[(1,-384),(2,-384),(4,-384),(8,-384),(16,-256),(32,-256),(64,-256)],[],[],0,false⟩
theorem valid269 : row269.valid = true := by decide +kernel

def row270 : Row := ⟨[7,11,21,26,38,44,49],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid270 : row270.valid = true := by decide +kernel

def row271 : Row := ⟨[7,11,21,26,38,44,76],1,[(1,-384),(2,-384),(4,-512),(8,-512),(16,-384),(32,-384),(64,-256)],[],[],0,false⟩
theorem valid271 : row271.valid = true := by decide +kernel

def row272 : Row := ⟨[7,11,21,26,38,76,82],1,[(1,-384),(2,-512),(4,-512),(8,-384),(16,-384),(32,-256),(64,-384)],[],[],0,false⟩
theorem valid272 : row272.valid = true := by decide +kernel

def row273 : Row := ⟨[7,11,21,26,44,49,50],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid273 : row273.valid = true := by decide +kernel

def row274 : Row := ⟨[7,11,21,38,76,82,97],1,[(1,-384),(2,-384),(4,-384),(8,-256),(16,-256),(32,-256),(64,-384)],[],[],0,false⟩
theorem valid274 : row274.valid = true := by decide +kernel

def row275 : Row := ⟨[7,11,21,41,50,81,97],1,[(1,-640),(2,-512),(4,-384),(8,-384),(16,-512),(32,-512),(64,-384)],[],[],0,false⟩
theorem valid275 : row275.valid = true := by decide +kernel

def row276 : Row := ⟨[7,11,13,14,19,21,22,25],0,[(1,-5),(2,-4),(4,-4),(8,-3),(16,-3),(32,-1),(64,-1)],[],[],1,false⟩
theorem valid276 : row276.valid = true := by decide +kernel

def row277 : Row := ⟨[7,11,13,14,19,21,22,35],0,[(1,-5),(2,-5),(4,-4),(8,-3),(16,-3),(32,-2),(64,-1)],[],[],1,false⟩
theorem valid277 : row277.valid = true := by decide +kernel

def row278 : Row := ⟨[7,11,13,14,19,21,25,35],0,[(1,-6),(2,-5),(4,-4),(8,-4),(16,-3),(32,-2),(64,-1)],[],[],1,false⟩
theorem valid278 : row278.valid = true := by decide +kernel

def row279 : Row := ⟨[7,11,13,14,19,21,26,28],0,[(1,-1),(2,-1),(4,-1),(8,-1)],[],[],0,false⟩
theorem valid279 : row279.valid = true := by decide +kernel

def row280 : Row := ⟨[7,11,13,14,19,21,26,35],0,[(1,-1),(2,-1),(4,-1),(8,-1)],[],[],0,false⟩
theorem valid280 : row280.valid = true := by decide +kernel

def row281 : Row := ⟨[7,11,13,14,19,21,26,38],0,[(1,-1),(2,-1),(4,-1),(8,-1)],[],[],0,false⟩
theorem valid281 : row281.valid = true := by decide +kernel

def row282 : Row := ⟨[7,11,13,14,19,21,35,37],0,[(1,-5),(2,-4),(4,-4),(8,-3),(16,-2),(32,-2),(64,-1)],[],[],1,false⟩
theorem valid282 : row282.valid = true := by decide +kernel

def row283 : Row := ⟨[7,11,13,14,19,21,35,38],0,[(1,-1),(2,-1),(4,-1),(8,-1)],[],[],0,false⟩
theorem valid283 : row283.valid = true := by decide +kernel

def row284 : Row := ⟨[7,11,13,14,19,21,35,41],0,[(1,-1),(2,-1),(4,-1),(8,-1)],[],[],0,false⟩
theorem valid284 : row284.valid = true := by decide +kernel

def row285 : Row := ⟨[7,11,13,14,19,21,35,67],0,[(1,-7),(2,-6),(4,-5),(8,-4),(16,-3),(32,-2),(64,-2)],[],[],1,false⟩
theorem valid285 : row285.valid = true := by decide +kernel

def row286 : Row := ⟨[7,11,13,14,19,21,35,69],0,[(1,-1),(2,-1),(4,-1),(8,-1)],[],[],0,false⟩
theorem valid286 : row286.valid = true := by decide +kernel

def row287 : Row := ⟨[7,11,13,14,19,21,35,70],0,[(1,-1),(2,-1),(4,-1),(8,-1)],[],[],0,false⟩
theorem valid287 : row287.valid = true := by decide +kernel

def row288 : Row := ⟨[7,11,13,14,19,21,35,73],0,[(1,-1),(2,-1),(4,-1),(8,-1)],[],[],0,false⟩
theorem valid288 : row288.valid = true := by decide +kernel

def row289 : Row := ⟨[7,11,13,14,19,21,38,41],0,[(1,-1),(2,-1),(4,-1),(8,-1)],[],[],0,false⟩
theorem valid289 : row289.valid = true := by decide +kernel

def row290 : Row := ⟨[7,11,13,14,19,21,38,70],0,[(1,-1),(2,-1),(4,-1),(8,-1)],[],[],0,false⟩
theorem valid290 : row290.valid = true := by decide +kernel

def row291 : Row := ⟨[7,11,13,14,19,21,41,73],0,[(1,-1),(2,-1),(4,-1),(8,-1)],[],[],0,false⟩
theorem valid291 : row291.valid = true := by decide +kernel

def row292 : Row := ⟨[7,11,13,14,19,28,37,42],0,[(1,-1),(2,-1),(4,-1),(8,-1)],[],[],0,false⟩
theorem valid292 : row292.valid = true := by decide +kernel

def row293 : Row := ⟨[7,11,13,14,19,28,37,69],0,[(1,-1),(2,-1),(4,-1),(8,-1)],[],[],0,false⟩
theorem valid293 : row293.valid = true := by decide +kernel

def row294 : Row := ⟨[7,11,13,14,19,28,37,70],0,[(1,-1),(2,-1),(4,-1),(8,-1)],[],[],0,false⟩
theorem valid294 : row294.valid = true := by decide +kernel

def row295 : Row := ⟨[7,11,13,19,21,25,35,37],0,[(1,-6),(2,-4),(4,-4),(8,-3),(16,-3),(32,-2),(64,-1)],[],[],1,false⟩
theorem valid295 : row295.valid = true := by decide +kernel

def row296 : Row := ⟨[7,11,13,19,21,25,35,67],0,[(1,-4),(2,-3),(4,-2),(8,-2),(16,-2),(32,-1),(64,-1)],[],[],1,false⟩
theorem valid296 : row296.valid = true := by decide +kernel

def row297 : Row := ⟨[7,11,13,19,21,25,35,69],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1)],[],[],0,false⟩
theorem valid297 : row297.valid = true := by decide +kernel

def row298 : Row := ⟨[7,11,13,19,21,25,35,97],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid298 : row298.valid = true := by decide +kernel

def row299 : Row := ⟨[7,11,13,19,21,26,28,38],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid299 : row299.valid = true := by decide +kernel

def row300 : Row := ⟨[7,11,13,19,21,26,28,41],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid300 : row300.valid = true := by decide +kernel

def row301 : Row := ⟨[7,11,13,19,21,26,35,38],0,[(1,-2),(2,-2),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid301 : row301.valid = true := by decide +kernel

def row302 : Row := ⟨[7,11,13,19,21,26,35,41],0,[(1,-2),(2,-2),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid302 : row302.valid = true := by decide +kernel

def row303 : Row := ⟨[7,11,13,19,21,26,35,67],0,[(1,-2),(2,-2),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid303 : row303.valid = true := by decide +kernel

def row304 : Row := ⟨[7,11,13,19,21,26,35,70],1,[(1,-512),(2,-576),(4,-448),(8,-384),(16,-384),(32,-256),(64,-320)],[],[],64,false⟩
theorem valid304 : row304.valid = true := by decide +kernel

def row305 : Row := ⟨[7,11,13,19,21,26,35,73],1,[(1,-640),(2,-576),(4,-448),(8,-512),(16,-384),(32,-256),(64,-320)],[],[],64,false⟩
theorem valid305 : row305.valid = true := by decide +kernel

def row306 : Row := ⟨[7,11,13,19,21,26,38,41],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid306 : row306.valid = true := by decide +kernel

def row307 : Row := ⟨[7,11,13,19,21,26,38,70],1,[(1,-768),(2,-896),(4,-640),(8,-512),(16,-512),(32,-384),(64,-384)],[],[],0,false⟩
theorem valid307 : row307.valid = true := by decide +kernel

def row308 : Row := ⟨[7,11,13,19,21,26,41,49],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid308 : row308.valid = true := by decide +kernel

def row309 : Row := ⟨[7,11,13,19,21,26,41,73],1,[(1,-1024),(2,-896),(4,-640),(8,-768),(16,-512),(32,-384),(64,-384)],[],[],0,false⟩
theorem valid309 : row309.valid = true := by decide +kernel

def row310 : Row := ⟨[7,11,13,19,21,26,41,81],1,[(1,-640),(2,-512),(4,-384),(8,-384),(16,-384),(32,-256),(64,-256)],[],[],0,false⟩
theorem valid310 : row310.valid = true := by decide +kernel

def row311 : Row := ⟨[7,11,13,19,21,35,37,67],0,[(1,-5),(2,-4),(4,-3),(8,-2),(16,-2),(32,-2),(64,-1)],[],[],1,false⟩
theorem valid311 : row311.valid = true := by decide +kernel

def row312 : Row := ⟨[7,11,13,19,21,35,37,70],0,[(1,-2),(2,-2),(4,-2),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid312 : row312.valid = true := by decide +kernel

def row313 : Row := ⟨[7,11,13,19,21,35,37,73],0,[(1,-3),(2,-2),(4,-2),(8,-2),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid313 : row313.valid = true := by decide +kernel

def row314 : Row := ⟨[7,11,13,19,21,35,38,67],0,[(1,-3),(2,-3),(4,-2),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid314 : row314.valid = true := by decide +kernel

def row315 : Row := ⟨[7,11,13,19,21,35,38,69],0,[(1,-2),(2,-2),(4,-2),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid315 : row315.valid = true := by decide +kernel

def row316 : Row := ⟨[7,11,13,19,21,35,38,70],0,[(1,-2),(2,-2),(4,-2),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid316 : row316.valid = true := by decide +kernel

def row317 : Row := ⟨[7,11,13,19,21,35,38,97],1,[(1,-768),(2,-640),(4,-384),(8,-384),(16,-384),(32,-512),(64,-256)],[],[],0,false⟩
theorem valid317 : row317.valid = true := by decide +kernel

def row318 : Row := ⟨[7,11,13,19,21,35,41,49],0,[(1,-2),(2,-2),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid318 : row318.valid = true := by decide +kernel

def row319 : Row := ⟨[7,11,13,19,21,35,41,67],0,[(1,-2),(2,-2),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid319 : row319.valid = true := by decide +kernel

def row320 : Row := ⟨[7,11,13,19,21,35,41,69],0,[(1,-3),(2,-2),(4,-2),(8,-2),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid320 : row320.valid = true := by decide +kernel

def row321 : Row := ⟨[7,11,13,19,21,35,41,81],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid321 : row321.valid = true := by decide +kernel

def row322 : Row := ⟨[7,11,13,19,21,35,67,97],0,[(1,-3),(2,-2),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid322 : row322.valid = true := by decide +kernel

def row323 : Row := ⟨[7,11,13,19,21,35,69,97],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid323 : row323.valid = true := by decide +kernel

def row324 : Row := ⟨[7,11,13,19,21,35,70,73],1,[(1,-896),(2,-768),(4,-768),(8,-640),(16,-384),(32,-384),(64,-512)],[],[],0,false⟩
theorem valid324 : row324.valid = true := by decide +kernel

def row325 : Row := ⟨[7,11,13,19,21,35,70,97],1,[(1,-768),(2,-640),(4,-640),(8,-384),(16,-384),(32,-512),(64,-512)],[],[],0,false⟩
theorem valid325 : row325.valid = true := by decide +kernel

def row326 : Row := ⟨[7,11,13,19,21,35,73,81],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid326 : row326.valid = true := by decide +kernel

def row327 : Row := ⟨[7,11,13,19,21,35,73,97],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid327 : row327.valid = true := by decide +kernel

def row328 : Row := ⟨[7,11,13,19,21,38,41,49],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid328 : row328.valid = true := by decide +kernel

def row329 : Row := ⟨[7,11,13,19,21,38,41,97],1,[(1,-640),(2,-512),(4,-512),(8,-384),(16,-256),(32,-384),(64,-384)],[],[],0,false⟩
theorem valid329 : row329.valid = true := by decide +kernel

def row330 : Row := ⟨[7,11,13,19,21,38,70,97],1,[(1,-768),(2,-640),(4,-640),(8,-384),(16,-384),(32,-512),(64,-512)],[],[],0,false⟩
theorem valid330 : row330.valid = true := by decide +kernel

def row331 : Row := ⟨[7,11,13,19,21,41,49,73],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid331 : row331.valid = true := by decide +kernel

def row332 : Row := ⟨[7,11,13,19,21,41,49,97],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid332 : row332.valid = true := by decide +kernel

def row333 : Row := ⟨[7,11,13,19,21,41,73,97],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid333 : row333.valid = true := by decide +kernel

def row334 : Row := ⟨[7,11,13,19,21,41,81,97],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid334 : row334.valid = true := by decide +kernel

def row335 : Row := ⟨[7,11,13,19,22,28,37,38],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid335 : row335.valid = true := by decide +kernel

def row336 : Row := ⟨[7,11,13,19,22,28,37,42],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid336 : row336.valid = true := by decide +kernel

def row337 : Row := ⟨[7,11,13,19,22,28,37,49],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid337 : row337.valid = true := by decide +kernel

def row338 : Row := ⟨[7,11,13,19,22,28,37,69],1,[(1,-768),(2,-640),(4,-768),(8,-640),(16,-512),(32,-384),(64,-384)],[],[],0,false⟩
theorem valid338 : row338.valid = true := by decide +kernel

def row339 : Row := ⟨[7,11,13,19,22,28,37,70],1,[(1,-469),(2,-469),(4,-555),(8,-384),(16,-384),(32,-299),(64,-299)],[],[],41,false⟩
theorem valid339 : row339.valid = true := by decide +kernel

def row340 : Row := ⟨[7,11,13,19,22,28,37,81],1,[(1,-512),(2,-384),(4,-384),(8,-384),(16,-384),(32,-256),(64,-256)],[],[],0,false⟩
theorem valid340 : row340.valid = true := by decide +kernel

def row341 : Row := ⟨[7,11,13,19,22,28,42,49],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid341 : row341.valid = true := by decide +kernel

def row342 : Row := ⟨[7,11,13,19,22,28,42,74],1,[(1,-512),(2,-640),(4,-512),(8,-640),(16,-512),(32,-384),(64,-384)],[],[],0,false⟩
theorem valid342 : row342.valid = true := by decide +kernel

def row343 : Row := ⟨[7,11,13,19,22,35,42,49],0,[(1,-2),(2,-2),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid343 : row343.valid = true := by decide +kernel

def row344 : Row := ⟨[7,11,13,19,22,35,42,67],0,[(1,-2),(2,-2),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid344 : row344.valid = true := by decide +kernel

def row345 : Row := ⟨[7,11,13,19,22,35,42,70],1,[(1,-768),(2,-896),(4,-640),(8,-512),(16,-384),(32,-512),(64,-384)],[],[],0,false⟩
theorem valid345 : row345.valid = true := by decide +kernel

def row346 : Row := ⟨[7,11,13,19,22,35,69,70],0,[(1,-2),(2,-2),(4,-2),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid346 : row346.valid = true := by decide +kernel

def row347 : Row := ⟨[7,11,13,19,22,35,69,74],1,[(1,-640),(2,-640),(4,-512),(8,-512),(16,-384),(32,-256),(64,-384)],[],[],0,false⟩
theorem valid347 : row347.valid = true := by decide +kernel

def row348 : Row := ⟨[7,11,13,19,22,35,69,81],1,[(1,-640),(2,-555),(4,-469),(8,-384),(16,-469),(32,-299),(64,-384)],[],[],42,false⟩
theorem valid348 : row348.valid = true := by decide +kernel

def row349 : Row := ⟨[7,11,13,19,22,35,74,81],1,[(1,-640),(2,-640),(4,-384),(8,-512),(16,-512),(32,-256),(64,-384)],[],[],0,false⟩
theorem valid349 : row349.valid = true := by decide +kernel

def row350 : Row := ⟨[7,11,13,19,22,37,42,49],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid350 : row350.valid = true := by decide +kernel

def row351 : Row := ⟨[7,11,13,19,22,37,42,70],1,[(1,-640),(2,-768),(4,-640),(8,-512),(16,-384),(32,-512),(64,-384)],[],[],0,false⟩
theorem valid351 : row351.valid = true := by decide +kernel

def row352 : Row := ⟨[7,11,13,19,22,37,49,69],1,[(1,-768),(2,-640),(4,-512),(8,-384),(16,-512),(32,-384),(64,-384)],[],[],0,false⟩
theorem valid352 : row352.valid = true := by decide +kernel

def row353 : Row := ⟨[7,11,13,19,22,37,49,81],1,[(1,-768),(2,-640),(4,-512),(8,-384),(16,-512),(32,-384),(64,-384)],[],[],0,false⟩
theorem valid353 : row353.valid = true := by decide +kernel

def row354 : Row := ⟨[7,11,13,19,28,37,42,49],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid354 : row354.valid = true := by decide +kernel

def row355 : Row := ⟨[7,11,13,19,28,37,42,70],1,[(1,-384),(2,-384),(4,-384),(8,-384),(16,-256),(32,-256),(64,-256)],[],[],0,false⟩
theorem valid355 : row355.valid = true := by decide +kernel

def row356 : Row := ⟨[7,11,13,19,28,37,42,73],1,[(1,-640),(2,-512),(4,-512),(8,-640),(16,-384),(32,-384),(64,-256)],[],[],0,false⟩
theorem valid356 : row356.valid = true := by decide +kernel

def row357 : Row := ⟨[7,11,13,19,28,37,49,69],1,[(1,-640),(2,-384),(4,-512),(8,-512),(16,-384),(32,-384),(64,-256)],[],[],0,false⟩
theorem valid357 : row357.valid = true := by decide +kernel

def row358 : Row := ⟨[7,11,13,19,28,37,49,73],1,[(1,-640),(2,-384),(4,-512),(8,-512),(16,-384),(32,-384),(64,-256)],[],[],0,false⟩
theorem valid358 : row358.valid = true := by decide +kernel

def row359 : Row := ⟨[7,11,13,19,28,37,49,81],1,[(1,-640),(2,-384),(4,-512),(8,-512),(16,-512),(32,-384),(64,-384)],[],[],0,false⟩
theorem valid359 : row359.valid = true := by decide +kernel

def row360 : Row := ⟨[7,11,13,19,28,37,70,81],1,[(1,-512),(2,-384),(4,-512),(8,-384),(16,-384),(32,-256),(64,-384)],[],[],0,false⟩
theorem valid360 : row360.valid = true := by decide +kernel

def row361 : Row := ⟨[7,11,13,19,28,38,42,49],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid361 : row361.valid = true := by decide +kernel

def row362 : Row := ⟨[7,11,13,19,28,38,42,70],1,[(1,-384),(2,-512),(4,-512),(8,-384),(16,-384),(32,-384),(64,-256)],[],[],0,false⟩
theorem valid362 : row362.valid = true := by decide +kernel

def row363 : Row := ⟨[7,11,13,19,35,49,69,81],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid363 : row363.valid = true := by decide +kernel

def row364 : Row := ⟨[7,11,13,19,35,69,81,97],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid364 : row364.valid = true := by decide +kernel

def row365 : Row := ⟨[7,11,13,19,35,70,74,81],1,[(1,-512),(2,-512),(4,-384),(8,-384),(16,-384),(32,-256),(64,-384)],[],[],0,false⟩
theorem valid365 : row365.valid = true := by decide +kernel

def row366 : Row := ⟨[7,11,13,19,35,70,81,97],1,[(1,-640),(2,-512),(4,-512),(8,-256),(16,-384),(32,-384),(64,-384)],[],[],0,false⟩
theorem valid366 : row366.valid = true := by decide +kernel

def row367 : Row := ⟨[7,11,13,19,37,49,73,81],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid367 : row367.valid = true := by decide +kernel

def row368 : Row := ⟨[7,11,13,19,37,49,81,97],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid368 : row368.valid = true := by decide +kernel

def row369 : Row := ⟨[7,11,13,19,37,70,81,97],1,[(1,-640),(2,-512),(4,-512),(8,-256),(16,-384),(32,-384),(64,-384)],[],[],0,false⟩
theorem valid369 : row369.valid = true := by decide +kernel

def row370 : Row := ⟨[7,11,13,19,38,42,49,97],10000,[(1,-6440000),(2,-5005850),(4,-4820000),(8,-4820000),(16,-4389003),(32,-6009003),(64,-3200000)],[(7,[(7,3853),(8,6147)]),(11,[(7,3853),(8,6147)]),(13,[(8,8172),(9,1828)]),(19,[(9,10000)]),(38,[(9,10000)]),(42,[(9,10000)]),(49,[(6,9557),(7,443)]),(97,[(9,2852),(10,7148)])],[(92,5808)],64512,false⟩
theorem valid370 : row370.valid = true := by decide +kernel

def row371 : Row := ⟨[7,11,13,19,38,42,70,74],1,[(1,-555),(2,-640),(4,-469),(8,-469),(16,-299),(32,-384),(64,-384)],[],[],42,false⟩
theorem valid371 : row371.valid = true := by decide +kernel

def row372 : Row := ⟨[7,11,13,19,38,42,70,97],1,[(1,-512),(2,-512),(4,-384),(8,-384),(16,-256),(32,-384),(64,-384)],[],[],0,false⟩
theorem valid372 : row372.valid = true := by decide +kernel

def row373 : Row := ⟨[7,11,13,22,26,28,38,42],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid373 : row373.valid = true := by decide +kernel

def row374 : Row := ⟨[7,11,13,22,26,28,38,49],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid374 : row374.valid = true := by decide +kernel

def row375 : Row := ⟨[7,11,13,22,26,28,38,70],1,[(1,-640),(2,-768),(4,-768),(8,-512),(16,-640),(32,-384),(64,-384)],[],[],0,false⟩
theorem valid375 : row375.valid = true := by decide +kernel

def row376 : Row := ⟨[7,11,13,22,26,28,38,74],1,[(1,-384),(2,-512),(4,-384),(8,-384),(16,-384),(32,-256),(64,-256)],[],[],0,false⟩
theorem valid376 : row376.valid = true := by decide +kernel

def row377 : Row := ⟨[7,11,13,22,26,28,49,81],1,[(1,-640),(2,-512),(4,-512),(8,-512),(16,-640),(32,-384),(64,-384)],[],[],0,false⟩
theorem valid377 : row377.valid = true := by decide +kernel

def row378 : Row := ⟨[7,11,13,22,26,38,42,49],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid378 : row378.valid = true := by decide +kernel

def row379 : Row := ⟨[7,11,13,22,26,38,42,70],1,[(1,-640),(2,-768),(4,-512),(8,-512),(16,-384),(32,-384),(64,-384)],[],[],0,false⟩
theorem valid379 : row379.valid = true := by decide +kernel

def row380 : Row := ⟨[7,11,13,22,26,38,42,76],1,[(1,-384),(2,-384),(4,-512),(8,-512),(16,-384),(32,-384),(64,-256)],[],[],0,false⟩
theorem valid380 : row380.valid = true := by decide +kernel

def row381 : Row := ⟨[7,11,13,22,26,38,44,49],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid381 : row381.valid = true := by decide +kernel

def row382 : Row := ⟨[7,11,13,22,26,38,44,70],1,[(1,-384),(2,-512),(4,-512),(8,-384),(16,-384),(32,-384),(64,-256)],[],[],0,false⟩
theorem valid382 : row382.valid = true := by decide +kernel

def row383 : Row := ⟨[7,11,13,22,26,38,44,74],1,[(1,-384),(2,-512),(4,-384),(8,-512),(16,-384),(32,-384),(64,-256)],[],[],0,false⟩
theorem valid383 : row383.valid = true := by decide +kernel

def row384 : Row := ⟨[7,11,19,28,37,41,49,69],1,[(1,-512),(2,-384),(4,-512),(8,-384),(16,-384),(32,-384),(64,-256)],[],[],0,false⟩
theorem valid384 : row384.valid = true := by decide +kernel

def row385 : Row := ⟨[7,11,19,28,37,41,50,81],1,[(1,-512),(2,-384),(4,-384),(8,-384),(16,-512),(32,-384),(64,-256)],[],[],0,false⟩
theorem valid385 : row385.valid = true := by decide +kernel

def row386 : Row := ⟨[7,11,19,28,37,41,69,73],1,[(1,-640),(2,-384),(4,-512),(8,-512),(16,-512),(32,-384),(64,-384)],[],[],0,false⟩
theorem valid386 : row386.valid = true := by decide +kernel

def row387 : Row := ⟨[7,11,19,28,37,41,69,81],1,[(1,-640),(2,-384),(4,-512),(8,-512),(16,-512),(32,-384),(64,-384)],[],[],0,false⟩
theorem valid387 : row387.valid = true := by decide +kernel

def row388 : Row := ⟨[7,11,19,28,37,42,70,73],1,[(1,-384),(2,-384),(4,-384),(8,-384),(16,-256),(32,-256),(64,-256)],[],[],0,false⟩
theorem valid388 : row388.valid = true := by decide +kernel

def row389 : Row := ⟨[7,11,19,35,69,73,81,97],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid389 : row389.valid = true := by decide +kernel

def row390 : Row := ⟨[7,11,19,35,69,73,81,98],1,[(1,-640),(2,-512),(4,-384),(8,-384),(16,-384),(32,-512),(64,-512)],[],[],0,false⟩
theorem valid390 : row390.valid = true := by decide +kernel

def row391 : Row := ⟨[7,11,19,35,69,73,82,98],1,[(1,-512),(2,-512),(4,-384),(8,-384),(16,-384),(32,-384),(64,-512)],[],[],0,false⟩
theorem valid391 : row391.valid = true := by decide +kernel

def row392 : Row := ⟨[7,11,19,37,41,49,69,73],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid392 : row392.valid = true := by decide +kernel

def row393 : Row := ⟨[7,11,19,37,41,50,81,97],1,[(1,-640),(2,-512),(4,-384),(8,-384),(16,-512),(32,-512),(64,-384)],[],[],0,false⟩
theorem valid393 : row393.valid = true := by decide +kernel

def row394 : Row := ⟨[7,11,19,37,41,50,81,98],10000,[(1,-6584499),(2,-5612765),(4,-3596382),(8,-3596382),(16,-4480000),(32,-5612765),(64,-4180000)],[(7,[(7,2592),(8,7408)]),(11,[(7,2592),(8,7408)]),(19,[(8,10000)]),(37,[(7,2592),(8,7408)]),(41,[(7,2592),(8,7408)]),(50,[(8,10000)]),(81,[(9,3807),(10,6193)]),(98,[(9,10000)])],[(92,35399)],-187345,false⟩
theorem valid394 : row394.valid = true := by decide +kernel

def row395 : Row := ⟨[7,11,19,37,41,50,97,98],1,[(1,-512),(2,-512),(4,-384),(8,-384),(16,-384),(32,-512),(64,-384)],[],[],0,false⟩
theorem valid395 : row395.valid = true := by decide +kernel

def row396 : Row := ⟨[7,11,19,37,42,70,73,97],1,[(1,-512),(2,-512),(4,-384),(8,-384),(16,-256),(32,-384),(64,-384)],[],[],0,false⟩
theorem valid396 : row396.valid = true := by decide +kernel

def row397 : Row := ⟨[7,11,19,37,42,70,97,98],1,[(1,-512),(2,-512),(4,-384),(8,-384),(16,-256),(32,-384),(64,-384)],[],[],0,false⟩
theorem valid397 : row397.valid = true := by decide +kernel

def row398 : Row := ⟨[7,11,21,26,28,38,41,44],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid398 : row398.valid = true := by decide +kernel

def row399 : Row := ⟨[7,11,21,26,28,38,41,49],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid399 : row399.valid = true := by decide +kernel

def row400 : Row := ⟨[7,11,21,26,28,38,41,76],1,[(1,-384),(2,-384),(4,-512),(8,-512),(16,-384),(32,-384),(64,-256)],[],[],0,false⟩
theorem valid400 : row400.valid = true := by decide +kernel

def row401 : Row := ⟨[7,11,13,14,19,21,22,25,26],0,[(1,-4),(2,-4),(4,-3),(8,-3),(16,-3),(32,-1),(64,-1)],[],[],1,false⟩
theorem valid401 : row401.valid = true := by decide +kernel

def row402 : Row := ⟨[7,11,13,14,19,21,22,25,35],0,[(1,-7),(2,-6),(4,-5),(8,-4),(16,-4),(32,-2),(64,-1)],[],[],1,false⟩
theorem valid402 : row402.valid = true := by decide +kernel

def row403 : Row := ⟨[7,11,13,14,19,21,22,35,37],0,[(1,-6),(2,-5),(4,-5),(8,-3),(16,-3),(32,-2),(64,-1)],[],[],1,false⟩
theorem valid403 : row403.valid = true := by decide +kernel

def row404 : Row := ⟨[7,11,13,14,19,21,22,35,67],0,[(1,-4),(2,-4),(4,-3),(8,-2),(16,-2),(32,-1),(64,-1)],[],[],1,false⟩
theorem valid404 : row404.valid = true := by decide +kernel

def row405 : Row := ⟨[7,11,13,14,19,21,22,35,69],0,[(1,-1),(2,-1),(4,-1),(16,-1)],[],[],0,false⟩
theorem valid405 : row405.valid = true := by decide +kernel

def row406 : Row := ⟨[7,11,13,14,19,21,25,35,37],0,[(1,-7),(2,-5),(4,-5),(8,-4),(16,-3),(32,-2),(64,-1)],[],[],1,false⟩
theorem valid406 : row406.valid = true := by decide +kernel

def row407 : Row := ⟨[7,11,13,14,19,21,25,35,67],0,[(1,-5),(2,-4),(4,-3),(8,-3),(16,-2),(32,-1),(64,-1)],[],[],1,false⟩
theorem valid407 : row407.valid = true := by decide +kernel

def row408 : Row := ⟨[7,11,13,14,19,21,25,35,69],0,[(1,-1),(2,-1),(4,-1),(8,-1)],[],[],0,false⟩
theorem valid408 : row408.valid = true := by decide +kernel

def row409 : Row := ⟨[7,11,13,14,19,21,26,28,38],0,[(1,-1),(2,-1),(4,-1),(8,-1)],[],[],0,false⟩
theorem valid409 : row409.valid = true := by decide +kernel

def row410 : Row := ⟨[7,11,13,14,19,21,26,35,38],0,[(1,-1),(2,-1),(4,-1),(8,-1)],[],[],0,false⟩
theorem valid410 : row410.valid = true := by decide +kernel

def row411 : Row := ⟨[7,11,13,14,19,21,26,35,67],0,[(1,-1),(2,-1),(4,-1),(8,-1)],[],[],0,false⟩
theorem valid411 : row411.valid = true := by decide +kernel

def row412 : Row := ⟨[7,11,13,14,19,21,26,35,70],0,[(1,-1),(2,-1),(4,-1),(8,-1)],[],[],0,false⟩
theorem valid412 : row412.valid = true := by decide +kernel

def row413 : Row := ⟨[7,11,13,14,19,21,26,38,41],0,[(1,-1),(2,-1),(4,-1),(8,-1)],[],[],0,false⟩
theorem valid413 : row413.valid = true := by decide +kernel

def row414 : Row := ⟨[7,11,13,14,19,21,26,38,70],0,[(1,-1),(2,-1),(4,-1),(8,-1)],[],[],0,false⟩
theorem valid414 : row414.valid = true := by decide +kernel

def row415 : Row := ⟨[7,11,13,14,19,21,35,37,67],0,[(1,-6),(2,-5),(4,-4),(8,-3),(16,-2),(32,-2),(64,-1)],[],[],1,false⟩
theorem valid415 : row415.valid = true := by decide +kernel

def row416 : Row := ⟨[7,11,13,14,19,21,35,37,70],0,[(1,-1),(2,-1),(4,-1),(8,-1)],[],[],0,false⟩
theorem valid416 : row416.valid = true := by decide +kernel

def row417 : Row := ⟨[7,11,13,14,19,21,35,37,73],0,[(1,-1),(2,-1),(4,-1),(8,-1)],[],[],0,false⟩
theorem valid417 : row417.valid = true := by decide +kernel

def row418 : Row := ⟨[7,11,13,14,19,21,35,38,67],0,[(1,-1),(2,-1),(4,-1),(8,-1)],[],[],0,false⟩
theorem valid418 : row418.valid = true := by decide +kernel

def row419 : Row := ⟨[7,11,13,14,19,21,35,38,69],0,[(1,-1),(2,-1),(4,-1),(8,-1)],[],[],0,false⟩
theorem valid419 : row419.valid = true := by decide +kernel

def row420 : Row := ⟨[7,11,13,14,19,21,35,41,67],0,[(1,-1),(2,-1),(4,-1),(8,-1)],[],[],0,false⟩
theorem valid420 : row420.valid = true := by decide +kernel

def row421 : Row := ⟨[7,11,13,14,19,21,35,41,69],0,[(1,-1),(2,-1),(4,-1),(8,-1)],[],[],0,false⟩
theorem valid421 : row421.valid = true := by decide +kernel

def row422 : Row := ⟨[7,11,13,14,19,21,35,70,73],0,[(1,-1),(2,-1),(4,-1),(8,-1)],[],[],0,false⟩
theorem valid422 : row422.valid = true := by decide +kernel

def row423 : Row := ⟨[7,11,13,14,19,28,37,42,70],0,[(1,-1),(2,-1),(4,-1),(8,-1)],[],[],0,false⟩
theorem valid423 : row423.valid = true := by decide +kernel

def row424 : Row := ⟨[7,11,13,19,21,25,35,37,41],0,[(1,-5),(2,-3),(4,-3),(8,-3),(16,-2),(32,-2),(64,-1)],[],[],1,false⟩
theorem valid424 : row424.valid = true := by decide +kernel

def row425 : Row := ⟨[7,11,13,19,21,25,35,37,67],0,[(1,-7),(2,-5),(4,-4),(8,-3),(16,-3),(32,-2),(64,-1)],[],[],1,false⟩
theorem valid425 : row425.valid = true := by decide +kernel

def row426 : Row := ⟨[7,11,13,19,21,25,35,37,73],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1)],[],[],0,false⟩
theorem valid426 : row426.valid = true := by decide +kernel

def row427 : Row := ⟨[7,11,13,19,21,25,35,37,97],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid427 : row427.valid = true := by decide +kernel

def row428 : Row := ⟨[7,11,13,19,21,25,35,67,97],0,[(1,-3),(2,-2),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid428 : row428.valid = true := by decide +kernel

def row429 : Row := ⟨[7,11,13,19,21,25,35,69,97],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid429 : row429.valid = true := by decide +kernel

def row430 : Row := ⟨[7,11,13,19,21,26,28,38,41],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid430 : row430.valid = true := by decide +kernel

def row431 : Row := ⟨[7,11,13,19,21,26,28,38,70],1,[(1,-512),(2,-640),(4,-640),(8,-512),(16,-512),(32,-384),(64,-384)],[],[],0,false⟩
theorem valid431 : row431.valid = true := by decide +kernel

def row432 : Row := ⟨[7,11,13,19,21,26,28,41,49],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid432 : row432.valid = true := by decide +kernel

def row433 : Row := ⟨[7,11,13,19,21,26,28,41,73],1,[(1,-768),(2,-640),(4,-640),(8,-768),(16,-512),(32,-384),(64,-384)],[],[],0,false⟩
theorem valid433 : row433.valid = true := by decide +kernel

def row434 : Row := ⟨[7,11,13,19,21,26,28,41,81],1,[(1,-589),(2,-435),(4,-435),(8,-410),(16,-410),(32,-256),(64,-256)],[],[],-27,false⟩
theorem valid434 : row434.valid = true := by decide +kernel

def row435 : Row := ⟨[7,11,13,19,21,26,35,38,41],0,[(1,-2),(2,-2),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid435 : row435.valid = true := by decide +kernel

def row436 : Row := ⟨[7,11,13,19,21,26,35,38,67],0,[(1,-2),(2,-2),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid436 : row436.valid = true := by decide +kernel

def row437 : Row := ⟨[7,11,13,19,21,26,35,38,70],1,[(1,-768),(2,-896),(4,-640),(8,-512),(16,-512),(32,-384),(64,-384)],[],[],0,false⟩
theorem valid437 : row437.valid = true := by decide +kernel

def row438 : Row := ⟨[7,11,13,19,21,26,35,41,49],0,[(1,-2),(2,-2),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid438 : row438.valid = true := by decide +kernel

def row439 : Row := ⟨[7,11,13,19,21,26,35,41,67],0,[(1,-2),(2,-2),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid439 : row439.valid = true := by decide +kernel

def row440 : Row := ⟨[7,11,13,19,21,26,35,41,73],1,[(1,-1024),(2,-896),(4,-640),(8,-768),(16,-512),(32,-384),(64,-384)],[],[],0,false⟩
theorem valid440 : row440.valid = true := by decide +kernel

def row441 : Row := ⟨[7,11,13,19,21,26,35,41,81],1,[(1,-768),(2,-640),(4,-384),(8,-384),(16,-512),(32,-384),(64,-256)],[],[],0,false⟩
theorem valid441 : row441.valid = true := by decide +kernel

def row442 : Row := ⟨[7,11,13,19,21,26,35,70,73],1,[(1,-640),(2,-640),(4,-512),(8,-512),(16,-384),(32,-256),(64,-384)],[],[],0,false⟩
theorem valid442 : row442.valid = true := by decide +kernel

def row443 : Row := ⟨[7,11,13,19,21,26,35,73,81],1,[(1,-597),(2,-512),(4,-384),(8,-427),(16,-427),(32,-256),(64,-341)],[],[],42,false⟩
theorem valid443 : row443.valid = true := by decide +kernel

def row444 : Row := ⟨[7,11,13,19,21,26,38,41,49],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid444 : row444.valid = true := by decide +kernel

def row445 : Row := ⟨[7,11,13,19,21,26,41,49,73],1,[(1,-768),(2,-640),(4,-384),(8,-512),(16,-512),(32,-384),(64,-384)],[],[],0,false⟩
theorem valid445 : row445.valid = true := by decide +kernel

def row446 : Row := ⟨[7,11,13,19,21,35,37,67,69],0,[(1,-3),(2,-2),(4,-2),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],1,false⟩
theorem valid446 : row446.valid = true := by decide +kernel

def row447 : Row := ⟨[7,11,13,19,21,35,37,67,70],0,[(1,-3),(2,-3),(4,-2),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid447 : row447.valid = true := by decide +kernel

def row448 : Row := ⟨[7,11,13,19,21,35,37,67,73],0,[(1,-4),(2,-3),(4,-2),(8,-2),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid448 : row448.valid = true := by decide +kernel

def row449 : Row := ⟨[7,11,13,19,21,35,37,70,73],1,[(1,-896),(2,-768),(4,-768),(8,-640),(16,-384),(32,-384),(64,-512)],[],[],0,false⟩
theorem valid449 : row449.valid = true := by decide +kernel

def row450 : Row := ⟨[7,11,13,19,21,35,37,73,81],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid450 : row450.valid = true := by decide +kernel

def row451 : Row := ⟨[7,11,13,19,21,35,38,67,70],0,[(1,-3),(2,-3),(4,-2),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid451 : row451.valid = true := by decide +kernel

def row452 : Row := ⟨[7,11,13,19,21,35,38,67,97],0,[(1,-8),(2,-7),(4,-4),(8,-2),(16,-2),(32,-3),(64,-3)],[],[],-1,false⟩
theorem valid452 : row452.valid = true := by decide +kernel

def row453 : Row := ⟨[7,11,13,19,21,35,38,69,70],0,[(1,-2),(2,-2),(4,-2),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid453 : row453.valid = true := by decide +kernel

def row454 : Row := ⟨[7,11,13,19,21,35,38,69,97],1,[(1,-768),(2,-640),(4,-512),(8,-384),(16,-384),(32,-512),(64,-384)],[],[],0,false⟩
theorem valid454 : row454.valid = true := by decide +kernel

def row455 : Row := ⟨[7,11,13,19,21,35,38,70,97],1,[(1,-768),(2,-640),(4,-640),(8,-384),(16,-384),(32,-512),(64,-512)],[],[],0,false⟩
theorem valid455 : row455.valid = true := by decide +kernel

def row456 : Row := ⟨[7,11,13,19,21,35,41,49,67],0,[(1,-2),(2,-2),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid456 : row456.valid = true := by decide +kernel

def row457 : Row := ⟨[7,11,13,19,21,35,41,49,69],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid457 : row457.valid = true := by decide +kernel

def row458 : Row := ⟨[7,11,13,19,21,35,41,67,81],0,[(1,-3),(2,-2),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid458 : row458.valid = true := by decide +kernel

def row459 : Row := ⟨[7,11,13,19,21,35,41,69,73],0,[(1,-3),(2,-2),(4,-2),(8,-2),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid459 : row459.valid = true := by decide +kernel

def row460 : Row := ⟨[7,11,13,19,21,35,41,69,81],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid460 : row460.valid = true := by decide +kernel

def row461 : Row := ⟨[7,11,13,19,21,35,41,69,97],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid461 : row461.valid = true := by decide +kernel

def row462 : Row := ⟨[7,11,13,19,21,35,41,81,97],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid462 : row462.valid = true := by decide +kernel

def row463 : Row := ⟨[7,11,13,19,21,35,70,73,81],1,[(1,-640),(2,-512),(4,-512),(8,-384),(16,-384),(32,-256),(64,-384)],[],[],0,false⟩
theorem valid463 : row463.valid = true := by decide +kernel

def row464 : Row := ⟨[7,11,13,19,21,35,70,73,97],1,[(1,-640),(2,-512),(4,-512),(8,-384),(16,-256),(32,-384),(64,-384)],[],[],0,false⟩
theorem valid464 : row464.valid = true := by decide +kernel

def row465 : Row := ⟨[7,11,13,19,21,35,73,81,97],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid465 : row465.valid = true := by decide +kernel

def row466 : Row := ⟨[7,11,13,19,21,38,41,49,97],1,[(1,-640),(2,-512),(4,-512),(8,-384),(16,-384),(32,-512),(64,-384)],[],[],0,false⟩
theorem valid466 : row466.valid = true := by decide +kernel

def row467 : Row := ⟨[7,11,13,19,21,41,49,73,81],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid467 : row467.valid = true := by decide +kernel

def row468 : Row := ⟨[7,11,13,19,21,41,49,73,97],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid468 : row468.valid = true := by decide +kernel

def row469 : Row := ⟨[7,11,13,19,22,28,37,38,42],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid469 : row469.valid = true := by decide +kernel

def row470 : Row := ⟨[7,11,13,19,22,28,37,38,69],1,[(1,-640),(2,-512),(4,-640),(8,-512),(16,-384),(32,-384),(64,-256)],[],[],0,false⟩
theorem valid470 : row470.valid = true := by decide +kernel

def row471 : Row := ⟨[7,11,13,19,22,28,37,42,49],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid471 : row471.valid = true := by decide +kernel

def row472 : Row := ⟨[7,11,13,19,22,28,37,42,70],1,[(1,-384),(2,-512),(4,-512),(8,-384),(16,-384),(32,-384),(64,-256)],[],[],0,false⟩
theorem valid472 : row472.valid = true := by decide +kernel

def row473 : Row := ⟨[7,11,13,19,22,28,37,49,69],1,[(1,-512),(2,-384),(4,-512),(8,-384),(16,-384),(32,-384),(64,-256)],[],[],0,false⟩
theorem valid473 : row473.valid = true := by decide +kernel

def row474 : Row := ⟨[7,11,13,19,22,28,37,49,81],10000,[(1,-6692367),(2,-4928355),(4,-5351416),(8,-4711416),(16,-6170771),(32,-4189820),(64,-3442546)],[(7,[(7,10000)]),(11,[(9,10000)]),(13,[(7,3619),(8,6381)]),(19,[(8,10000)]),(22,[(8,3947),(9,6053)]),(28,[(9,6210),(10,3790)]),(37,[(9,6210),(10,3790)]),(49,[(6,2127),(7,7873)]),(81,[(9,8983),(10,1017)])],[(106,20000)],57557,false⟩
theorem valid474 : row474.valid = true := by decide +kernel

def row475 : Row := ⟨[7,11,13,19,22,35,42,49,67],0,[(1,-2),(2,-2),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid475 : row475.valid = true := by decide +kernel

def row476 : Row := ⟨[7,11,13,19,22,35,42,70,74],1,[(1,-640),(2,-768),(4,-512),(8,-512),(16,-384),(32,-384),(64,-384)],[],[],0,false⟩
theorem valid476 : row476.valid = true := by decide +kernel

def row477 : Row := ⟨[7,11,13,19,22,35,69,74,81],1,[(1,-512),(2,-512),(4,-384),(8,-384),(16,-384),(32,-256),(64,-384)],[],[],0,false⟩
theorem valid477 : row477.valid = true := by decide +kernel

def row478 : Row := ⟨[7,11,13,19,22,37,49,69,81],1,[(1,-768),(2,-640),(4,-512),(8,-384),(16,-512),(32,-384),(64,-384)],[],[],0,false⟩
theorem valid478 : row478.valid = true := by decide +kernel

def row479 : Row := ⟨[7,11,13,19,28,37,42,49,73],1,[(1,-512),(2,-384),(4,-384),(8,-512),(16,-384),(32,-384),(64,-256)],[],[],0,false⟩
theorem valid479 : row479.valid = true := by decide +kernel

def row480 : Row := ⟨[7,11,13,19,28,37,42,70,73],1,[(1,-384),(2,-384),(4,-384),(8,-384),(16,-256),(32,-256),(64,-256)],[],[],0,false⟩
theorem valid480 : row480.valid = true := by decide +kernel

def row481 : Row := ⟨[7,11,13,19,28,37,49,69,81],1,[(1,-640),(2,-384),(4,-512),(8,-512),(16,-512),(32,-384),(64,-384)],[],[],0,false⟩
theorem valid481 : row481.valid = true := by decide +kernel

def row482 : Row := ⟨[7,11,13,19,28,37,49,73,81],1,[(1,-640),(2,-384),(4,-512),(8,-512),(16,-512),(32,-384),(64,-384)],[],[],0,false⟩
theorem valid482 : row482.valid = true := by decide +kernel

def row483 : Row := ⟨[7,11,13,19,28,38,42,70,74],10000,[(1,-4275745),(2,-6427234),(4,-5351489),(8,-5351489),(16,-3744255),(32,-3200000),(64,-3200000)],[(7,[(8,10000)]),(11,[(8,10000)]),(13,[(7,6809),(8,3191)]),(19,[(9,10000)]),(28,[(9,10000)]),(38,[(7,6809),(8,3191)]),(42,[(7,6809),(8,3191)]),(70,[(7,6809),(8,3191)]),(74,[(7,6809),(8,3191)])],[(113,50226)],-198942,false⟩
theorem valid483 : row483.valid = true := by decide +kernel

def row484 : Row := ⟨[7,11,13,19,35,70,74,81,97],10000,[(1,-7267257),(2,-6134513),(4,-4707257),(8,-4707257),(16,-3840000),(32,-3840000),(64,-6134513)],[(7,[(7,8850),(8,1150)]),(11,[(8,10000)]),(13,[(10,10000)]),(19,[(8,10000)]),(35,[(8,10000)]),(70,[(8,1150),(9,8850)]),(74,[(8,1150),(9,8850)]),(81,[(8,10000)]),(97,[(8,10000)])],[(60,44602)],-211745,false⟩
theorem valid484 : row484.valid = true := by decide +kernel

def row485 : Row := ⟨[7,11,13,19,37,49,73,81,97],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid485 : row485.valid = true := by decide +kernel

def row486 : Row := ⟨[7,11,13,19,38,42,70,74,97],1,[(1,-512),(2,-512),(4,-384),(8,-384),(16,-256),(32,-384),(64,-384)],[],[],0,false⟩
theorem valid486 : row486.valid = true := by decide +kernel

def row487 : Row := ⟨[7,11,13,22,26,28,38,42,44],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid487 : row487.valid = true := by decide +kernel

def row488 : Row := ⟨[7,11,13,22,26,28,38,42,49],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid488 : row488.valid = true := by decide +kernel

def row489 : Row := ⟨[7,11,13,22,26,28,38,42,70],1,[(1,-384),(2,-512),(4,-512),(8,-384),(16,-384),(32,-384),(64,-256)],[],[],0,false⟩
theorem valid489 : row489.valid = true := by decide +kernel

def row490 : Row := ⟨[7,11,13,22,26,28,38,42,76],1,[(1,-384),(2,-384),(4,-512),(8,-512),(16,-384),(32,-384),(64,-256)],[],[],0,false⟩
theorem valid490 : row490.valid = true := by decide +kernel

def row491 : Row := ⟨[7,11,13,22,26,38,42,70,74],1,[(1,-640),(2,-768),(4,-512),(8,-512),(16,-384),(32,-384),(64,-384)],[],[],0,false⟩
theorem valid491 : row491.valid = true := by decide +kernel

def row492 : Row := ⟨[7,11,13,22,26,38,42,70,76],1,[(1,-384),(2,-512),(4,-512),(8,-512),(16,-384),(32,-384),(64,-384)],[],[],0,false⟩
theorem valid492 : row492.valid = true := by decide +kernel

def row493 : Row := ⟨[7,11,13,22,26,38,44,74,76],1,[(1,-384),(2,-512),(4,-512),(8,-512),(16,-384),(32,-384),(64,-384)],[],[],0,false⟩
theorem valid493 : row493.valid = true := by decide +kernel

def row494 : Row := ⟨[7,11,19,28,37,41,49,69,73],1,[(1,-640),(2,-384),(4,-512),(8,-512),(16,-512),(32,-384),(64,-384)],[],[],0,false⟩
theorem valid494 : row494.valid = true := by decide +kernel

def row495 : Row := ⟨[7,11,19,37,41,49,69,73,81],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid495 : row495.valid = true := by decide +kernel

def row496 : Row := ⟨[7,11,19,37,41,50,81,97,98],10000,[(1,-6038543),(2,-5105596),(4,-3200000),(8,-3200000),(16,-3887053),(32,-5105596),(64,-3887053)],[(7,[(7,6809),(8,3191)]),(11,[(7,6809),(8,3191)]),(19,[(8,10000)]),(37,[(7,6809),(8,3191)]),(41,[(7,6809),(8,3191)]),(50,[(8,9520),(9,480)]),(81,[(9,10000)]),(97,[(8,10000)]),(98,[(8,9520),(9,480)])],[(92,38079)],-171681,false⟩
theorem valid496 : row496.valid = true := by decide +kernel

def row497 : Row := ⟨[7,11,19,37,42,70,73,97,98],1,[(1,-512),(2,-512),(4,-384),(8,-384),(16,-256),(32,-384),(64,-384)],[],[],0,false⟩
theorem valid497 : row497.valid = true := by decide +kernel

def row498 : Row := ⟨[7,11,21,26,28,38,41,44,49],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid498 : row498.valid = true := by decide +kernel

def row499 : Row := ⟨[7,11,13,14,19,21,22,25,26,28],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1)],[],[],1,false⟩
theorem valid499 : row499.valid = true := by decide +kernel

def row500 : Row := ⟨[7,11,13,14,19,21,22,25,26,35],0,[(1,-3),(2,-3),(4,-2),(8,-2),(16,-2),(32,-1)],[],[],1,false⟩
theorem valid500 : row500.valid = true := by decide +kernel

def row501 : Row := ⟨[7,11,13,14,19,21,22,25,35,37],0,[(1,-4),(2,-3),(4,-3),(8,-2),(16,-2),(32,-1)],[],[],1,false⟩
theorem valid501 : row501.valid = true := by decide +kernel

def row502 : Row := ⟨[7,11,13,14,19,21,22,25,35,67],0,[(1,-6),(2,-5),(4,-4),(8,-3),(16,-3),(32,-1),(64,-1)],[],[],1,false⟩
theorem valid502 : row502.valid = true := by decide +kernel

def row503 : Row := ⟨[7,11,13,14,19,21,22,25,35,69],0,[(1,-1),(2,-1),(4,-1),(16,-1)],[],[],0,false⟩
theorem valid503 : row503.valid = true := by decide +kernel

def row504 : Row := ⟨[7,11,13,14,19,21,22,35,37,38],0,[(1,-2),(2,-2),(4,-2),(8,-1),(16,-1),(32,-1)],[],[],1,false⟩
theorem valid504 : row504.valid = true := by decide +kernel

def row505 : Row := ⟨[7,11,13,14,19,21,22,35,37,67],0,[(1,-7),(2,-6),(4,-5),(8,-3),(16,-3),(32,-2),(64,-1)],[],[],1,false⟩
theorem valid505 : row505.valid = true := by decide +kernel

def row506 : Row := ⟨[7,11,13,14,19,21,22,35,37,70],0,[(1,-1),(2,-1),(4,-1),(16,-1)],[],[],0,false⟩
theorem valid506 : row506.valid = true := by decide +kernel

def row507 : Row := ⟨[7,11,13,14,19,21,25,35,37,41],0,[(1,-3),(2,-2),(4,-2),(8,-2),(16,-1),(32,-1)],[],[],1,false⟩
theorem valid507 : row507.valid = true := by decide +kernel

def row508 : Row := ⟨[7,11,13,14,19,21,25,35,37,67],0,[(1,-8),(2,-6),(4,-5),(8,-4),(16,-3),(32,-2),(64,-1)],[],[],1,false⟩
theorem valid508 : row508.valid = true := by decide +kernel

def row509 : Row := ⟨[7,11,13,14,19,21,25,35,37,73],0,[(1,-1),(2,-1),(4,-1),(8,-1)],[],[],0,false⟩
theorem valid509 : row509.valid = true := by decide +kernel

def row510 : Row := ⟨[7,11,13,14,19,21,26,28,38,41],0,[(1,-1),(2,-1),(4,-1),(8,-1)],[],[],0,false⟩
theorem valid510 : row510.valid = true := by decide +kernel

def row511 : Row := ⟨[7,11,13,14,19,21,26,28,38,70],0,[(1,-1),(2,-1),(4,-1),(8,-1)],[],[],0,false⟩
theorem valid511 : row511.valid = true := by decide +kernel

def row512 : Row := ⟨[7,11,13,14,19,21,26,35,38,41],0,[(1,-1),(2,-1),(4,-1),(8,-1)],[],[],0,false⟩
theorem valid512 : row512.valid = true := by decide +kernel

def row513 : Row := ⟨[7,11,13,14,19,21,26,35,38,67],0,[(1,-1),(2,-1),(4,-1),(8,-1)],[],[],0,false⟩
theorem valid513 : row513.valid = true := by decide +kernel

def row514 : Row := ⟨[7,11,13,14,19,21,26,35,38,70],0,[(1,-1),(2,-1),(4,-1),(8,-1)],[],[],0,false⟩
theorem valid514 : row514.valid = true := by decide +kernel

def row515 : Row := ⟨[7,11,13,14,19,21,26,35,70,73],0,[(1,-1),(2,-1),(4,-1),(8,-1)],[],[],0,false⟩
theorem valid515 : row515.valid = true := by decide +kernel

def row516 : Row := ⟨[7,11,13,14,19,21,35,37,67,69],0,[(1,-4),(2,-3),(4,-3),(8,-2),(16,-1),(32,-1),(64,-1)],[],[],1,false⟩
theorem valid516 : row516.valid = true := by decide +kernel

def row517 : Row := ⟨[7,11,13,14,19,21,35,37,67,70],0,[(1,-1),(2,-1),(4,-1),(8,-1)],[],[],0,false⟩
theorem valid517 : row517.valid = true := by decide +kernel

def row518 : Row := ⟨[7,11,13,14,19,21,35,37,67,73],0,[(1,-1),(2,-1),(4,-1),(8,-1)],[],[],0,false⟩
theorem valid518 : row518.valid = true := by decide +kernel

def row519 : Row := ⟨[7,11,13,14,19,21,35,37,70,73],0,[(1,-1),(2,-1),(4,-1),(8,-1)],[],[],0,false⟩
theorem valid519 : row519.valid = true := by decide +kernel

def row520 : Row := ⟨[7,11,13,14,19,21,35,38,69,70],0,[(1,-1),(2,-1),(4,-1),(8,-1)],[],[],0,false⟩
theorem valid520 : row520.valid = true := by decide +kernel

def row521 : Row := ⟨[7,11,13,14,19,21,35,41,69,73],0,[(1,-1),(2,-1),(4,-1),(8,-1)],[],[],0,false⟩
theorem valid521 : row521.valid = true := by decide +kernel

def row522 : Row := ⟨[7,11,13,14,19,28,37,42,70,73],0,[(1,-1),(2,-1),(4,-1),(8,-1)],[],[],0,false⟩
theorem valid522 : row522.valid = true := by decide +kernel

def row523 : Row := ⟨[7,11,13,19,21,25,35,37,41,49],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],1,false⟩
theorem valid523 : row523.valid = true := by decide +kernel

def row524 : Row := ⟨[7,11,13,19,21,25,35,37,41,67],0,[(1,-6),(2,-4),(4,-3),(8,-3),(16,-2),(32,-2),(64,-1)],[],[],1,false⟩
theorem valid524 : row524.valid = true := by decide +kernel

def row525 : Row := ⟨[7,11,13,19,21,25,35,37,41,81],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1)],[],[],0,false⟩
theorem valid525 : row525.valid = true := by decide +kernel

def row526 : Row := ⟨[7,11,13,19,21,25,35,37,67,69],0,[(1,-5),(2,-3),(4,-3),(8,-2),(16,-2),(32,-1),(64,-1)],[],[],1,false⟩
theorem valid526 : row526.valid = true := by decide +kernel

def row527 : Row := ⟨[7,11,13,19,21,25,35,37,67,73],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1)],[],[],0,false⟩
theorem valid527 : row527.valid = true := by decide +kernel

def row528 : Row := ⟨[7,11,13,19,21,25,35,37,67,97],0,[(1,-3),(2,-2),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid528 : row528.valid = true := by decide +kernel

def row529 : Row := ⟨[7,11,13,19,21,25,35,37,73,81],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1)],[],[],0,false⟩
theorem valid529 : row529.valid = true := by decide +kernel

def row530 : Row := ⟨[7,11,13,19,21,25,35,37,73,97],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid530 : row530.valid = true := by decide +kernel

def row531 : Row := ⟨[7,11,13,19,21,26,28,38,41,49],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid531 : row531.valid = true := by decide +kernel

def row532 : Row := ⟨[7,11,13,19,21,26,28,41,49,73],10000,[(1,-8020000),(2,-4820000),(4,-4820000),(8,-6740000),(16,-6100000),(32,-3540000),(64,-3200000)],[(7,[(9,10000)]),(11,[(8,10000)]),(13,[(8,10000)]),(19,[(8,10000)]),(21,[(8,10000)]),(26,[(9,10000)]),(28,[(9,10000)]),(41,[(7,10000)]),(49,[(9,10000)]),(73,[(8,10000)])],[(102,89375)],-11250,false⟩
theorem valid532 : row532.valid = true := by decide +kernel

def row533 : Row := ⟨[7,11,13,19,21,26,35,38,41,49],0,[(1,-2),(2,-2),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid533 : row533.valid = true := by decide +kernel

def row534 : Row := ⟨[7,11,13,19,21,26,35,38,41,67],0,[(1,-2),(2,-2),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid534 : row534.valid = true := by decide +kernel

def row535 : Row := ⟨[7,11,13,19,21,26,35,38,67,70],0,[(1,-7),(2,-8),(4,-4),(8,-3),(16,-3),(32,-2),(64,-2)],[],[],-1,false⟩
theorem valid535 : row535.valid = true := by decide +kernel

def row536 : Row := ⟨[7,11,13,19,21,26,35,41,49,67],0,[(1,-2),(2,-2),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid536 : row536.valid = true := by decide +kernel

def row537 : Row := ⟨[7,11,13,19,21,26,35,41,49,73],1,[(1,-768),(2,-640),(4,-384),(8,-512),(16,-384),(32,-384),(64,-256)],[],[],0,false⟩
theorem valid537 : row537.valid = true := by decide +kernel

def row538 : Row := ⟨[7,11,13,19,21,26,35,41,67,73],0,[(1,-9),(2,-8),(4,-4),(8,-5),(16,-3),(32,-2),(64,-2)],[],[],-1,false⟩
theorem valid538 : row538.valid = true := by decide +kernel

def row539 : Row := ⟨[7,11,13,19,21,26,35,41,67,81],1,[(1,-1152),(2,-1024),(4,-384),(8,-512),(16,-512),(32,-384),(64,-384)],[],[],0,false⟩
theorem valid539 : row539.valid = true := by decide +kernel

def row540 : Row := ⟨[7,11,13,19,21,26,35,41,73,81],1,[(1,-768),(2,-640),(4,-384),(8,-512),(16,-512),(32,-384),(64,-384)],[],[],0,false⟩
theorem valid540 : row540.valid = true := by decide +kernel

def row541 : Row := ⟨[7,11,13,19,21,26,35,70,73,81],1,[(1,-512),(2,-512),(4,-384),(8,-384),(16,-384),(32,-256),(64,-384)],[],[],0,false⟩
theorem valid541 : row541.valid = true := by decide +kernel

def row542 : Row := ⟨[7,11,13,19,21,26,41,49,73,81],1,[(1,-768),(2,-640),(4,-384),(8,-512),(16,-512),(32,-384),(64,-384)],[],[],0,false⟩
theorem valid542 : row542.valid = true := by decide +kernel

def row543 : Row := ⟨[7,11,13,19,21,35,37,67,73,81],0,[(1,-3),(2,-2),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid543 : row543.valid = true := by decide +kernel

def row544 : Row := ⟨[7,11,13,19,21,35,37,70,73,81],1,[(1,-640),(2,-512),(4,-512),(8,-384),(16,-384),(32,-256),(64,-384)],[],[],0,false⟩
theorem valid544 : row544.valid = true := by decide +kernel

def row545 : Row := ⟨[7,11,13,19,21,35,37,73,81,97],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid545 : row545.valid = true := by decide +kernel

def row546 : Row := ⟨[7,11,13,19,21,35,38,69,70,97],1,[(1,-768),(2,-640),(4,-640),(8,-384),(16,-384),(32,-512),(64,-512)],[],[],0,false⟩
theorem valid546 : row546.valid = true := by decide +kernel

def row547 : Row := ⟨[7,11,13,19,21,35,41,49,69,73],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid547 : row547.valid = true := by decide +kernel

def row548 : Row := ⟨[7,11,13,19,21,35,41,49,69,97],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid548 : row548.valid = true := by decide +kernel

def row549 : Row := ⟨[7,11,13,19,21,35,41,67,81,97],0,[(1,-3),(2,-2),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid549 : row549.valid = true := by decide +kernel

def row550 : Row := ⟨[7,11,13,19,21,35,41,69,81,97],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid550 : row550.valid = true := by decide +kernel

def row551 : Row := ⟨[7,11,13,19,21,35,70,73,81,97],1,[(1,-640),(2,-512),(4,-512),(8,-384),(16,-384),(32,-384),(64,-512)],[],[],0,false⟩
theorem valid551 : row551.valid = true := by decide +kernel

def row552 : Row := ⟨[7,11,13,19,21,41,49,73,81,97],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid552 : row552.valid = true := by decide +kernel

def row553 : Row := ⟨[7,11,13,19,22,28,37,38,42,49],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid553 : row553.valid = true := by decide +kernel

def row554 : Row := ⟨[7,11,13,19,22,28,37,38,42,70],1,[(1,-384),(2,-512),(4,-512),(8,-384),(16,-384),(32,-384),(64,-256)],[],[],0,false⟩
theorem valid554 : row554.valid = true := by decide +kernel

def row555 : Row := ⟨[7,11,13,19,22,28,37,49,69,81],10000,[(1,-6819708),(2,-4480000),(4,-5709750),(8,-4180000),(16,-5709750),(32,-3494875),(64,-3494875)],[(7,[(7,1504),(8,8496)]),(11,[(9,5393),(10,4607)]),(13,[(7,10000)]),(19,[(8,10000)]),(22,[(8,10000)]),(28,[(9,10000)]),(37,[(7,3672),(8,6328)]),(49,[(7,3672),(8,6328)]),(69,[(7,3672),(8,6328)]),(81,[(7,3672),(8,6328)])],[(106,47805)],-199258,false⟩
theorem valid555 : row555.valid = true := by decide +kernel

def row556 : Row := ⟨[7,11,13,22,26,28,38,42,44,49],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid556 : row556.valid = true := by decide +kernel

def row557 : Row := ⟨[7,11,13,22,26,28,38,42,44,70],1,[(1,-384),(2,-512),(4,-512),(8,-384),(16,-384),(32,-384),(64,-256)],[],[],0,false⟩
theorem valid557 : row557.valid = true := by decide +kernel

def row558 : Row := ⟨[7,11,13,22,26,28,38,42,70,74],1,[(1,-384),(2,-512),(4,-512),(8,-512),(16,-384),(32,-384),(64,-384)],[],[],0,false⟩
theorem valid558 : row558.valid = true := by decide +kernel

def row559 : Row := ⟨[7,11,13,22,26,28,38,42,70,76],1,[(1,-384),(2,-512),(4,-512),(8,-512),(16,-384),(32,-384),(64,-384)],[],[],0,false⟩
theorem valid559 : row559.valid = true := by decide +kernel

def row560 : Row := ⟨[7,11,19,28,37,41,49,69,73,81],1,[(1,-640),(2,-384),(4,-512),(8,-512),(16,-512),(32,-384),(64,-384)],[],[],0,false⟩
theorem valid560 : row560.valid = true := by decide +kernel

def row561 : Row := ⟨[7,11,21,26,28,38,41,44,49,50],0,[(1,-1),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid561 : row561.valid = true := by decide +kernel

def row562 : Row := ⟨[7,11,13,14,19,21,22,25,26,35,67],0,[(1,-5),(2,-5),(4,-3),(8,-3),(16,-3),(32,-1),(64,-1)],[],[],1,false⟩
theorem valid562 : row562.valid = true := by decide +kernel

def row563 : Row := ⟨[7,11,13,14,19,21,22,25,35,37,67],0,[(1,-9),(2,-7),(4,-6),(8,-4),(16,-4),(32,-2),(64,-1)],[],[],1,false⟩
theorem valid563 : row563.valid = true := by decide +kernel

def row564 : Row := ⟨[7,11,13,14,19,21,22,35,37,38,67],0,[(1,-5),(2,-5),(4,-4),(8,-2),(16,-2),(32,-2),(64,-1)],[],[],1,false⟩
theorem valid564 : row564.valid = true := by decide +kernel

def row565 : Row := ⟨[7,11,13,14,19,21,22,35,37,67,69],0,[(1,-5),(2,-4),(4,-4),(8,-2),(16,-2),(32,-1),(64,-1)],[],[],1,false⟩
theorem valid565 : row565.valid = true := by decide +kernel

def row566 : Row := ⟨[7,11,13,14,19,21,22,35,37,67,70],0,[(1,-1),(2,-1),(4,-1),(16,-1)],[],[],0,false⟩
theorem valid566 : row566.valid = true := by decide +kernel

def row567 : Row := ⟨[7,11,13,14,19,21,25,35,37,41,67],0,[(1,-7),(2,-5),(4,-4),(8,-4),(16,-2),(32,-2),(64,-1)],[],[],1,false⟩
theorem valid567 : row567.valid = true := by decide +kernel

def row568 : Row := ⟨[7,11,13,14,19,21,25,35,37,67,69],0,[(1,-6),(2,-4),(4,-4),(8,-3),(16,-2),(32,-1),(64,-1)],[],[],1,false⟩
theorem valid568 : row568.valid = true := by decide +kernel

def row569 : Row := ⟨[7,11,13,14,19,21,25,35,37,67,73],0,[(1,-1),(2,-1),(4,-1),(8,-1)],[],[],0,false⟩
theorem valid569 : row569.valid = true := by decide +kernel

def row570 : Row := ⟨[7,11,13,14,19,21,26,35,38,41,67],0,[(1,-1),(2,-1),(4,-1),(8,-1)],[],[],0,false⟩
theorem valid570 : row570.valid = true := by decide +kernel

def row571 : Row := ⟨[7,11,13,14,19,21,26,35,38,67,70],0,[(1,-1),(2,-1),(4,-1),(8,-1)],[],[],0,false⟩
theorem valid571 : row571.valid = true := by decide +kernel

def row572 : Row := ⟨[7,11,13,19,21,25,35,37,41,49,67],0,[(1,-5),(2,-3),(4,-2),(8,-2),(16,-2),(32,-2),(64,-1)],[],[],1,false⟩
theorem valid572 : row572.valid = true := by decide +kernel

def row573 : Row := ⟨[7,11,13,19,21,25,35,37,41,67,69],0,[(1,-7),(2,-4),(4,-4),(8,-3),(16,-2),(32,-2),(64,-1)],[],[],1,false⟩
theorem valid573 : row573.valid = true := by decide +kernel

def row574 : Row := ⟨[7,11,13,19,21,25,35,37,41,67,81],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1)],[],[],0,false⟩
theorem valid574 : row574.valid = true := by decide +kernel

def row575 : Row := ⟨[7,11,13,19,21,25,35,37,41,81,97],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid575 : row575.valid = true := by decide +kernel

def row576 : Row := ⟨[7,11,13,19,21,25,35,37,67,69,97],0,[(1,-4),(2,-2),(4,-2),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid576 : row576.valid = true := by decide +kernel

def row577 : Row := ⟨[7,11,13,19,21,25,35,37,67,73,97],0,[(1,-3),(2,-2),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid577 : row577.valid = true := by decide +kernel

def row578 : Row := ⟨[7,11,13,19,21,25,35,37,73,81,97],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid578 : row578.valid = true := by decide +kernel

def row579 : Row := ⟨[7,11,13,19,21,26,28,41,49,73,81],10000,[(1,-9122979),(2,-4820000),(4,-4820000),(8,-6971489),(16,-6971489),(32,-3200000),(64,-3200000)],[(7,[(9,10000)]),(11,[(8,10000)]),(13,[(8,10000)]),(19,[(8,10000)]),(21,[(8,10000)]),(26,[(9,10000)]),(28,[(9,10000)]),(41,[(7,6809),(8,3191)]),(49,[(7,6809),(8,3191)]),(73,[(7,6809),(8,3191)]),(81,[(7,6809),(8,3191)])],[(102,134468)],-302585,false⟩
theorem valid579 : row579.valid = true := by decide +kernel

def row580 : Row := ⟨[7,11,13,19,21,26,35,38,41,49,67],0,[(1,-2),(2,-2),(4,-1),(8,-1),(16,-1),(32,-1)],[],[],0,false⟩
theorem valid580 : row580.valid = true := by decide +kernel

def row581 : Row := ⟨[7,11,13,19,21,26,35,41,49,67,73],1,[(1,-1152),(2,-1024),(4,-384),(8,-512),(16,-512),(32,-384),(64,-384)],[],[],0,false⟩
theorem valid581 : row581.valid = true := by decide +kernel

def row582 : Row := ⟨[7,11,13,19,21,26,35,41,49,73,81],1,[(1,-768),(2,-640),(4,-384),(8,-512),(16,-512),(32,-384),(64,-384)],[],[],0,false⟩
theorem valid582 : row582.valid = true := by decide +kernel

def row583 : Row := ⟨[7,11,13,19,21,35,37,67,73,81,97],0,[(1,-3),(2,-2),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid583 : row583.valid = true := by decide +kernel

def row584 : Row := ⟨[7,11,13,19,21,35,37,70,73,81,97],1,[(1,-640),(2,-512),(4,-512),(8,-384),(16,-384),(32,-384),(64,-512)],[],[],0,false⟩
theorem valid584 : row584.valid = true := by decide +kernel

def row585 : Row := ⟨[7,11,13,19,21,35,41,49,69,73,81],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid585 : row585.valid = true := by decide +kernel

def row586 : Row := ⟨[7,11,13,22,26,28,38,42,44,70,74],1,[(1,-384),(2,-512),(4,-512),(8,-512),(16,-384),(32,-384),(64,-384)],[],[],0,false⟩
theorem valid586 : row586.valid = true := by decide +kernel

def row587 : Row := ⟨[7,11,13,14,19,21,22,25,35,37,67,69],0,[(1,-7),(2,-5),(4,-5),(8,-3),(16,-3),(32,-1),(64,-1)],[],[],1,false⟩
theorem valid587 : row587.valid = true := by decide +kernel

def row588 : Row := ⟨[7,11,13,14,19,21,22,35,37,38,67,69],0,[(1,-6),(2,-5),(4,-5),(8,-2),(16,-2),(32,-2),(64,-1)],[],[],1,false⟩
theorem valid588 : row588.valid = true := by decide +kernel

def row589 : Row := ⟨[7,11,13,14,19,21,25,35,37,41,67,69],0,[(1,-8),(2,-5),(4,-5),(8,-4),(16,-2),(32,-2),(64,-1)],[],[],1,false⟩
theorem valid589 : row589.valid = true := by decide +kernel

def row590 : Row := ⟨[7,11,13,19,21,25,35,37,41,49,67,69],0,[(1,-6),(2,-3),(4,-3),(8,-2),(16,-2),(32,-2),(64,-1)],[],[],1,false⟩
theorem valid590 : row590.valid = true := by decide +kernel

def row591 : Row := ⟨[7,11,13,19,21,25,35,37,41,67,69,73],0,[(1,-4),(2,-2),(4,-2),(8,-2),(16,-1),(32,-1),(64,-1)],[],[],1,false⟩
theorem valid591 : row591.valid = true := by decide +kernel

def row592 : Row := ⟨[7,11,13,19,21,25,35,37,41,67,69,81],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1)],[],[],0,false⟩
theorem valid592 : row592.valid = true := by decide +kernel

def row593 : Row := ⟨[7,11,13,19,21,25,35,37,41,67,81,97],0,[(1,-3),(2,-2),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid593 : row593.valid = true := by decide +kernel

def row594 : Row := ⟨[7,11,13,19,21,26,35,41,49,67,73,81],1,[(1,-1152),(2,-1024),(4,-384),(8,-512),(16,-512),(32,-384),(64,-384)],[],[],0,false⟩
theorem valid594 : row594.valid = true := by decide +kernel

def row595 : Row := ⟨[7,11,13,19,21,35,41,49,69,73,81,97],0,[(1,-2),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid595 : row595.valid = true := by decide +kernel

def row596 : Row := ⟨[7,11,13,22,26,28,38,42,44,70,74,76],10000,[(1,-6900000),(2,-18640000),(4,-18640000),(8,-18640000),(16,-6900000),(32,-6900000),(64,-6900000)],[(7,[(11,10000)]),(11,[(11,10000)]),(13,[(11,10000)]),(22,[(11,10000)]),(26,[(11,10000)]),(28,[(11,10000)]),(38,[(11,10000)]),(42,[(11,10000)]),(44,[(11,10000)]),(70,[(11,10000)]),(74,[(11,10000)]),(76,[(11,10000)])],[(113,582500)],805000,false⟩
theorem valid596 : row596.valid = true := by decide +kernel

def row597 : Row := ⟨[7,11,13,14,19,21,22,35,37,38,67,69,70],0,[(1,-3),(2,-3),(4,-3),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],1,false⟩
theorem valid597 : row597.valid = true := by decide +kernel

def row598 : Row := ⟨[7,11,13,14,19,21,25,35,37,41,67,69,73],0,[(1,-5),(2,-3),(4,-3),(8,-3),(16,-1),(32,-1),(64,-1)],[],[],1,false⟩
theorem valid598 : row598.valid = true := by decide +kernel

def row599 : Row := ⟨[7,11,13,19,21,25,35,37,41,49,67,69,73],0,[(1,-7),(2,-3),(4,-3),(8,-3),(16,-2),(32,-2),(64,-1)],[],[],1,false⟩
theorem valid599 : row599.valid = true := by decide +kernel

def row600 : Row := ⟨[7,11,13,19,21,25,35,37,41,67,69,81,97],0,[(1,-4),(2,-2),(4,-2),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],0,false⟩
theorem valid600 : row600.valid = true := by decide +kernel

def row601 : Row := ⟨[7,11,13,19,21,25,35,37,41,49,67,69,73,81],0,[(1,-5),(2,-2),(4,-2),(8,-2),(16,-2),(32,-1),(64,-1)],[],[],1,false⟩
theorem valid601 : row601.valid = true := by decide +kernel

def row602 : Row := ⟨[7,11,13,19,21,25,35,37,41,49,67,69,73,81,97],0,[(1,-3),(2,-1),(4,-1),(8,-1),(16,-1),(32,-1),(64,-1)],[],[],1,false⟩
theorem valid602 : row602.valid = true := by decide +kernel

def row603 : Row := ⟨[7,25,42,52,76,82,97],1,[(1,-256),(2,-256),(4,-256),(8,-256),(16,-256),(32,-256),(64,-256)],[],[],0,true⟩
theorem valid603 : row603.valid = true := by decide +kernel

end LeapsInBounds.Proofs.QuadTable
