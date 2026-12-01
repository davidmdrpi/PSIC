# One-use key expansion with bounded quantum storage

**Result.** For the exact 256- and 512-bit samplers on main, the message-pair distinguishing advantage is at most $2^{-128}$ with 30,208 and 48,384 retained qubits, respectively. At 50,000 qubits, changing the 512-bit profile's block width from 128 to 133 bytes gives a bound of $2^{-280}$. This is a mathematical proof with executable parameter checks, and the dimension bound and all three instances are now machine-checked in Lean ([QuantumStorage](../PSIC/QuantumStorage.lean): `quantum_pair_sq_le`, `stratified_quantum`, `stratified512_quantum`, `blocks133_quantum`). The Lean results for 50,000 **classical** storage bits and multiple rounds have a different game. A one-use result at 50,000 qubits for either original layout remains open.

## Game

The million-bit broadcast $R$ and sampling key $K$ are independent and uniform. At the storage deadline the adversary has encoded $R$ as an arbitrary state on $E$, with $\dim E\le 2^q$. This bounds **all** adversary information correlated with the broadcast, including a retained classical transcript or a reference entangled with the encoder. Independent private coins can be fixed and averaged. The selected addresses are private during encoding. A fresh independent public Toeplitz seed $Z$ is drawn after the deadline. The adversary receives $K,Z$ and the ciphertext and may make any joint measurement with $E$.

We bound the difference between the acceptance probabilities for two fixed messages in one use. Its maximum is the trace distance $D(\rho,\sigma)=\|\rho-\sigma\|_1/2$ between the two final states. A pad-versus-uniform bound incurs a factor of two for this message-pair convention.

| Layout | Key bits | Sample bits $m$ | Late seed bits | Pad bits $\ell$ | Qubits $q$ | Certified message-pair bound |
|---|---:|---:|---:|---:|---:|---:|
| 40 × 32, 96-byte blocks (existing) | 200 | 30,720 | 30,975 | 256 | 30,208 | $2^{-128}$ |
| 48 × 16, 128-byte blocks (existing) | 192 | 49,152 | 49,663 | 512 | 48,384 | $2^{-128}$ |
| 48 × 16, 133-byte blocks (comparison) | 192 | 51,072 | 51,583 | 512 | 50,000 | $2^{-280}$ |

## Dimension and two-universal hashing

For each fixed $k$, the sampler copies $m$ distinct bits of a uniform broadcast, so its sample $Y$ is uniform. Write $\rho_y$ for the conditional density operator on $E$, averaging over every broadcast compatible with that sample and key. Since $\rho_y\le I_E$, the classical-quantum state satisfies
$\rho_{YKE}\le 2^{-m}I_Y\otimes\tau_K\otimes I_E$, where $\tau_K$ is uniform. Normalizing the identity on $E$ gives $H_{\min}(Y\mid KE)\ge m-q$. This is already a lower bound on smooth min-entropy at smoothing radius zero. A classical sample also has nonnegative conditional min-entropy.

Here is a direct proof of the trace-distance constant with the **actual** side-information marginal. Fix $k$, put $A_y=2^{-m}\rho_y$, $A=\sum_y A_y$, and $L=2^\ell$. For hash seed $z$ and output $v$, set $B_{zv}=\sum_{y:H_z(y)=v}A_y-A/L$. On expanding the square,
$$
\mathbb E_z\sum_v \operatorname{tr}(B_{zv}^2)
=\sum_{y,y'}(\Pr_z[H_z(y)=H_z(y')]-1/L)\operatorname{tr}(A_yA_{y'})
\le \sum_y\operatorname{tr}(A_y^2)\le 2^{-m}.
$$
Two-universality makes every off-diagonal coefficient nonpositive, and $\operatorname{tr}(A_y A_{y'})\ge0$ for positive operators even when they do not commute. The last inequality uses $\operatorname{tr}(\rho_y^2)\le1$. By $\|B\|_1\le\sqrt{\dim E}\|B\|_2$, Cauchy–Schwarz over outputs, and Jensen over seeds, the disclosed-seed pad distance is at most $\tfrac12\sqrt{L\,2^{q-m}}$. Averaging over disclosed keys preserves the bound. XOR by either message preserves trace distance and fixes the uniform ideal pad. Thus
$$
\mathrm{Adv}_{\rm pair}\le\min\{1,\;2^{(\ell+q-m)/2}\}.
$$

The target requires $m\ge q+\ell+256$ for this certificate. At $q=50000,\ell=512$ the threshold is 50,768 bits. With 48 equal byte-aligned blocks, 132 bytes each gives 50,688 bits; 133 is the first width that suffices. This costs 1,920 additional read bits per round and fits in the original broadcast (817,152 positions). This proof works even for public fixed sampling positions: its resource advantage comes from reading more uniform bits than the adversary can retain. The open question is precisely whether **secret** sampling gives the original layouts security when the adversary can store an entire sample. [PSIC Toeplitz universality](../PSIC/LeftoverHash.lean) · [Tomamichel, Schaffner, Smith and Renner, quantum leftover hashing, Theorem 6](https://arxiv.org/abs/1002.2436)

## Why a small purified-distance smoothing budget stalls at 50,000

There is a concrete obstruction to applying the smooth leftover-hash bound to the *whole sample state* in a single step. Let $d$ be the key length. Both original samples fit in 50,000 bits. An allowed classical memory can retain the sample for one fixed key $k_0$. The joint event that $K=k_0$ and the stored sample equals $Y$ then has probability $p=2^{-d}$. Thus $H_{\min}(Y\mid KE)\le d$ for this encoding.

This obstruction survives purified-distance smoothing at $\eta\le2^{-128}$. For any candidate smoothed state let $p'$ be the probability of the same event. Apply the event measurement, include missing trace as a failure outcome for subnormalized states, and use fidelity monotonicity. The Euclidean distance between square roots of the outcome probabilities is at most $\sqrt{2}\eta$ because its square is $2(1-F)\le2(1-F^2)$. Hence $\sqrt{p'}\ge\sqrt p-\sqrt 2\,\eta$. Here $d=192$ or $200$, so $\sqrt 2\,\eta<\sqrt p/4$ and $p'>p/2$. A state with conditional min-entropy at least $h$ has $p'\le2^{-h}$: the event tests a particular guess of $Y$ on one disclosed key. Equivalently its positive test operator sums to at most identity over $Y$. Consequently $H_{\min}^{\eta}(Y\mid KE)\le d+1$. This is below even the output length of either profile. In the actual message-pair game the contribution **from that one key** is at most $2^{-d}$; the calculation does not determine the advantage from other keys. [Smooth min-entropy and purified distance](https://arxiv.org/abs/1002.2436)

The classical Lean proof in [BlockSampler.ext_extractsQ](../PSIC/BlockSampler.lean) splits each key's sample distribution into good and bad mass and charges the bad mass after averaging over keys. For this encoding, charging the entire branch $K=k_0$ costs at most $2^{-d}$ because the conditional distinguishing advantage is at most one. A quantum counterpart would need to control the remaining keys while retaining the adversary's quantum side information.

The general sampling theorem of König and Renner also needs a finite-parameter check. In their Corollary 6.19 use $rc$ blocks of alphabet size $2^b$ and choose one block in each of $r$ rows of $c$ columns. Then $\kappa=c/b$ satisfies their $0.15$ cutoff for both profiles. The finite loss comes elsewhere. Mark half of each row zero and half one. For any accuracy $\xi<1/2$, an all-zero selection fails the one-sided averaging test with probability at least $2^{-r}$. Equation (9) and Corollary 6.19 give the added smoothing budget $\varepsilon'=2\cdot 2^{-\xi n\log_2|\mathcal X|}+3\varepsilon^{1/4}$, with $n=rc$ and $\log_2|\mathcal X|=b$. Its second term is therefore at least $3\,2^{-r/4}$ (with $r=40$ or $48$). Choosing $\xi\ge1/2$ instead costs $3\xi$ in the entropy **rate**, whose input is at most one. This corollary cannot certify the desired error here. This argument uses the exact stratified sampling law. [König and Renner, Definition 2.1 and Corollary 6.19](https://arxiv.org/pdf/0712.4291)

## Next target for the original layouts

Seek a **trace-distance** approximation to the sampled cq state, averaging over disclosed keys. One sufficient target is a normalized cq state with the same classical key marginal, average trace distance $\mu\le2^{-130}$ from the real sampled state, and $H_{\min}(Y\mid KE)\ge\ell+258$ in that approximating state. The independent hash seed can be added afterward. Contractivity costs $\mu$ in each of the two message experiments; quantum leftover hashing costs at most $2^{(\ell-h)/2}$ between their approximating states. Thus $2\mu+2^{(\ell-h)/2}\le2^{-128}$. This lemma still needs a proof for the two original samplers. Another route is to bound the disclosed-key average of the hashed trace distance directly. Quantum key reuse would also require a game tracking the evolving quantum memory across rounds.

Run **python3 scripts/quantum_storage_bounds.py** for the finite inequalities and a small noncommuting-memory check.
