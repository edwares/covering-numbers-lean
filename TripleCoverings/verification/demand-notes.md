## Certificate format

In `demand.json` the masks use zero-based bits. The order of records follows `verify.representatives(2)` with separated cliques skipped. For each record the table of `bounds` contains one vector `[d, w0,...,w10]` per inequality. The order is first the positive group masses, then all active masks in order with threshold m for heavy masks and zero otherwise, and finally total demand greater than 2m+2.

The grouped weights were found using floating-point LP followed by rational reconstruction. The standalone `demand.py` checker uses exact integers only. The Lean proof does not read this data. Its only inputs besides the problem itself are the explicit choices of masks, groups and sets in the source.
