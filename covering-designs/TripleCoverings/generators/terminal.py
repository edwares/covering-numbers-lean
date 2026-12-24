from generate import *
s="""module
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

"""
for i,r in enumerate(info(2)[0][-1]):
 s+=f'theorem end2_{i} : Excl 2 (pack {list(r)}) := endTwo _ (by decide +kernel)\n'
s+='end TripleCover.Search\n'
(where/'Terminal.lean').write_text(s)
for h in (1,2):gen(h)
