# Stratified key expansion for 256-bit and 512-bit pads

Both profiles use a uniform million-bit broadcast, a 50,000-bit classical storage bound, and an independent public seed drawn after storage. The first construction below gives a 256-bit pad; the [second profile](#a-192-bit-key-for-a-512-bit-pad) gives a 512-bit pad.

## A 200-bit key for a 256-bit pad

In the classical, one-use game of `PSIC.KeyExpansion`, a uniform 200-bit secret selects 30,720 bits of a uniform million-bit broadcast. A public seed then hashes the retained sample into a 256-bit pad. If the adversary commits to at most 50,000 stored bits before learning the key and the independent seed, its distinguishing advantage between any two messages is at most $2^{-128}$.

**Proof status: mechanized.** The statement is proved in Lean on `main` as
`PSIC.StratifiedKey.stratified_extracts` (`KeyExpansion.Extracts Ext (2^949870) (2^-130)`)
and `PSIC.StratifiedKey.stratified_bsm` (message-pair advantage `≤ 2^-128`). The general
argument is in `PSIC/BlockSampler.lean`. This document is the worked, human-readable
proof, carried over from draft PR #2 (closed as superseded). The Python reference
`scripts/stratified_extractor.py` implements both stages and checks the error
inequalities with integers. Run `python scripts/stratified_extractor.py`.

**One numerical difference from the Lean proof.** The proof below counts the
`C(40,2) = 780` unordered pairs of selected blocks in step 3 and keeps the factor `½`
of total variation in step 4, so each of the three errors is at most `2^-132`. The Lean
proof uses a looser bound: all `40² = 1,600` ordered row pairs and no `½` factor, which
makes the hashing term `2^-138` instead of `2^-140.2`. Its total,
`2^-2158 + 40(107/1248)^39 + 2^-138`, is still below `2^-130`. **Both reach the same
security target:** `Extracts` error `≤ 2^-130` and BSM advantage `≤ 2^-128`. The script
checks both budgets.

| Step below | Lean |
|---|---|
| 1. Strings with many heavy block values | `BlockSampler.card_prefix_tree`, `card_heavyAt`, `card_many_heavy`, `card_fiber_blocks` |
| 2. Fewer than two light blocks selected | `BlockSampler.amgm_prod`, `card_bad_keys`, `frac_bad_keys` |
| 3. Atoms of the good sample | `BlockSampler.card_light_le`, `card_two_light`, `card_good_atom` |
| 4. Hashing the good mass | `LeftoverHash.lhl_l1`, `toeplitz_universal`; composed in `BlockSampler.ext_extracts` |
| Storage theorem | `KeyExpansion.bsm_of_extractor_params`, applied in `StratifiedKey.stratified_bsm` |
| Reuse over `T` fresh broadcasts (beyond this document) | `KeyReuse.stratified_reuse`: advantage `≤ T · 2^{-128}` |

### Construction

Lay out the first 983,040 broadcast bits as 40 rows of 32 consecutive blocks of 768 bits. Ignore the remaining 16,960 bits. The secret supplies an independent, uniform five-bit column in each row. Read that block as the broadcast passes, then concatenate the 40 selected blocks in row order. Let $Y$ denote the resulting 30,720-bit string.

After the broadcast and the adversary's storage commitment, obtain 30,975 fresh, independent **public** seed bits $z$. The output bit numbered $i$, for $0\le i<256$, is

$$ H_z(Y)_i=\bigoplus_{j=0}^{30719} Y_j z_{255-i+j}. $$

These are the entries of a binary Toeplitz matrix. For any two different samples, let $j_0$ be the largest bit index where they differ. The 256 output-difference equations have distinct pivots $z_{255-i+j_0}$. In order of increasing pivot index, each equation uses only that pivot and smaller indices. Thus the difference is uniform over all 256-bit strings for uniform $z$, and the collision probability is $2^{-256}$.

The sample occupies 3,840 bytes. The secret is 25 bytes and the pad is 32 bytes. The public seed can be sent in 3,872 bytes with one unused bit. The sample positions must stay private during storage commitment. The joint view used below discloses both the secret and the public seed afterward.

### Finite proof for every flat source

Fix any $A\subseteq\{0,1\}^{1000000}$ with $|A|\ge2^{949870}$ and let $X$ be uniform on $A$. All prefix probabilities below are taken under this distribution. The counting argument allows arbitrary dependence among its bits.

**1. Count source strings with many predictable block values.** Order the 1,280 blocks by row, then by column. At a particular prefix, call a next block value *heavy* if its conditional probability exceeds $2^{-272}$. There are at most $2^{272}$ heavy values per prefix. Ignore prefixes of zero probability. If a specified set of 108 block indices must have heavy values, there are at most $2^{1000000-108(768-272)}$ source strings satisfying those restrictions. This follows by counting choices down the prefix tree, with all unused tail bits unrestricted. A union bound over the indices gives

$$ p_1\le {1280\choose108} 2^{50130-108(768-272)}\le2^{-2158}, $$

where the last inequality uses $\binom{1280}{108}\le2^{1280}$. This count concerns realized heavy values along a string, so the heavy indices may vary with the string.

**2. Bound the chance of missing two light blocks.** Fix any remaining string and write $b_i$ for the number of its heavy values in row $i$. Then $\sum_i b_i\le107$. If fewer than two selected values are light, there is a row whose deletion leaves 39 heavy selections. For each deleted row, independence of the secret columns gives a product of 39 factors $b_i/32$. AM–GM and a union bound over the deleted row yield

$$ p_2\le40\left(\frac{107}{39\cdot32}\right)^{39}\le2^{-132}. $$

Let the good event consist of at most 107 heavy values along the source string and at least two selected light values. Its complement has probability at most $p_1+p_2$ over the source and secret key.

**3. Bound atoms of the good sample for each disclosed key.** Fix a key and a sample value $y$. For any particular pair of its selected block indices $i<j$, the probability that the two values equal the specified parts of $y$ and both are light is at most $2^{-544}$. Indeed, conditioned on the prefix before $j$, the second prescribed light value contributes at most $2^{-272}$. The first agreement and lightness are already decided at that prefix, and their unconditional probability is also at most $2^{-272}$. This argument does not assume that the block values are independent.

Define $q_y=\Pr_X[Y=y,\,\mathrm{good}\mid K=k]$ for this fixed key and $a=\sum_y q_y$. A union bound over the possible pairs gives $\max_y q_y\le {40\choose2}2^{-544}=:u$. These are subprobabilities. Renormalizing them would introduce a factor depending on the key.

**4. Hash the good mass with the seed disclosed.** Put $L=2^{256}$. For fixed $k,z$, write $q_z(v)=\sum_{y:H_z(y)=v}q_y$. Expanding the square and using the collision probability above gives

$$ \mathbb E_z\sum_v(q_z(v)-a/L)^2
       =(1-1/L)\sum_y q_y^2\le u a. $$

Cauchy–Schwarz, first over the outputs and then over the uniform seed, gives $\mathbb E_z\frac12\sum_v|q_z(v)-a/L|\le\tfrac12\sqrt{L u a}\le\tfrac12\sqrt{L u}=:p_3\le2^{-132}$. On the complementary mass the corresponding distance costs at most $1-a$. Averaging over the key costs at most $p_1+p_2$ for that term. Averaging conditional distances is exactly the joint statistical distance when the output is accompanied by both uniform seeds. Therefore the distance between $(K,Z,H_Z(Y))$ and $(K,Z,U_{256})$ is at most $p_1+p_2+p_3\le3\cdot2^{-132}<2^{-130}$. This covers every Boolean distinguisher in `Extracts`.

### Apply the repository's storage theorem

Take $s=50000$, $\tau=2^{949870}$ and $\varepsilon=\delta=2^{-130}$. Then $\tau 2^s=\delta 2^{1000000}$ exactly. The conclusion of `bsm_of_extractor_params` gives message-pair advantage at most $2(\varepsilon+\delta)=2^{-128}$. This is **56 bits of net expansion per use** when counting secret bits. It assumes the broadcast is uniform and that the late public seed is independently uniform. Reuse with the same broadcast or correlated seeds would require its own joint-view analysis.

Run `python scripts/stratified_extractor.py` to check the three finite inequalities and the Lean budget. The proof uses the sample-then-extract approach and two-universal hashing. The constants above come from the block counts in steps 1–3. [Vadhan, locally computable extractors](https://people.seas.harvard.edu/~salil/research/localext-abs.html) · [Leftover hash lemma](https://crypto.stanford.edu/pbc/notes/crypto/session.html)

## A 192-bit key for a 512-bit pad

Both profiles use a uniform million-bit broadcast and allow 50,000 bits of classical storage. The 512-bit profile spends more reads and fresh public randomness to produce a longer pad.

| Quantity per round | 256-bit pad | 512-bit pad |
|---|---:|---:|
| Rows × columns × bits per block | 40 × 32 × 768 | 48 × 16 × 1,024 |
| Secret key bits | 200 | 192 |
| Broadcast bits read | 30,720 | 49,152 |
| Independent public seed bits after storage | 30,975 | 49,663 |
| Pad bits minus key bits for one use | 56 | 320 |

For the 512-bit pad, each four-bit key digit selects one block from its row. There are 768 blocks and 213,568 unused broadcast bits. Call a realized block value heavy when its conditional probability exceeds $2^{-400}$. With cutoff 99, the three terms in the extractor error satisfy

- heavy strings: $p_1 \le 2^{50130+768-99(1024-400)}=2^{-10878}$,
- fewer than two light selections on the remaining strings: $p_2 \le 48(98/752)^{47}<2^{-132}$,
- hashing the good mass: $p_3 \le 48\sqrt{2^{512}}\,2^{-400}<2^{-138}$.

Their sum is below $2^{-130}$. The storage reduction gives message-pair advantage at most $2^{-128}$. Across $T$ fresh independent broadcasts and late independent seeds, the same key gives advantage at most $T/2^{128}$ for two fixed equal-length message sequences, with adaptive classical storage and final key disclosure.

The Lean statements are `stratified_extractsQ`, `stratified_bsm` and `stratified_reuse` in [PSIC.StratifiedKey512](../PSIC/StratifiedKey512.lean). The Python reference implements both profiles. Existing callers default to `PAD_256`. For the 512-bit profile, supply a 24-byte shared key and a callback `read_at(byte_offset, byte_count)` during broadcast reception:

```python
from scripts.stratified_extractor import PAD_512, extract_pad, sample_blocks

sample = sample_blocks(secret, read_at, profile=PAD_512)
# After the storage commitment, both parties receive the same fresh public seed.
pad = extract_pad(sample, public_seed, profile=PAD_512)
```

The sample is 6,144 bytes and the pad is 64 bytes. The public seed occupies 6,208 bytes; its high padding bit is ignored.
