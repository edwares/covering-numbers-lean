module
public import TripleCover.Frame
public import TripleCover.One
public import TripleCover.Two
@[expose] public section
namespace TripleCover.Search

theorem end1_0 : Excl 1 (pack [206,316,481,626,665,775,938,980]) := by
  intro m B T hm hB hc p F hp
  exact one_impossible T hm hB hc p (fun u hu => (pack_spec _ _).mp (hp u hu))
    (F.mass hB) F.widths F.meet F.same

theorem endTwo (K : List ℕ) (hk : K ∈ Two.survivors) : Excl 2 (pack K) := by
  intro m B T hm hB hc p F hp
  exact Two.impossible T hm hB hc p K hk (fun u hu => (pack_spec _ _).mp (hp u hu))
    (F.mass hB) F.meet

theorem end2_0 : Excl 2 (pack [121, 181, 206, 227, 252, 345, 405, 1641, 1701, 1842, 1865, 1925]) := endTwo _ (by decide +kernel)
theorem end2_1 : Excl 2 (pack [121, 182, 227, 252, 569, 946, 970, 1078, 1842, 1866, 1925]) := endTwo _ (by decide +kernel)
theorem end2_2 : Excl 2 (pack [121, 182, 227, 252, 569, 946, 1078, 1393, 1841, 1842, 1866, 1925]) := endTwo _ (by decide +kernel)
theorem end2_3 : Excl 2 (pack [121, 182, 451, 476, 569, 946, 1078, 1393, 1642, 1701, 1841, 1842]) := endTwo _ (by decide +kernel)
theorem end2_4 : Excl 2 (pack [121, 227, 252, 345, 569, 793, 946, 970, 1842, 1866, 1925, 2017]) := endTwo _ (by decide +kernel)
theorem end2_5 : Excl 2 (pack [121, 227, 252, 345, 569, 793, 946, 1393, 1841, 1842, 1866, 1925, 2017]) := endTwo _ (by decide +kernel)
theorem end2_6 : Excl 2 (pack [121, 227, 252, 345, 569, 793, 1393, 1641, 1841, 1842, 1865, 1866, 1925, 2017]) := endTwo _ (by decide +kernel)
theorem end2_7 : Excl 2 (pack [227, 252, 945, 970, 1842, 1865, 1925, 1926, 2017, 2018]) := endTwo _ (by decide +kernel)
theorem end2_8 : Excl 2 (pack [227, 252, 945, 1394, 1841, 1842, 1865, 1926, 2017, 2018]) := endTwo _ (by decide +kernel)
theorem end2_9 : Excl 2 (pack [227, 252, 945, 1701, 1841, 1842, 1865, 1925, 1926, 2017, 2018]) := endTwo _ (by decide +kernel)
theorem end2_10 : Excl 2 (pack [227, 252, 1841, 1842, 1865, 1866, 1925, 1926, 2017, 2018]) := endTwo _ (by decide +kernel)
end TripleCover.Search
