# Integer search records

Version 1.00 · Dave Goel · 28 December 2026

The following excerpts record the computations used in §§2, 4 and 5. Each search
supplies an explicit hypothesis of the corresponding Lean deduction. These logs
are evidence for the computations. The proof library does not execute the searches,
verify their implementations or certify the counts. The rational vertex tests in
§3 are separate computations evaluated in Lean.

## Section 2

The search used the squared threshold 31/250. For each primitive direction and
order it chose a section basis within the integer box of radius 10. For each prime
power in the order it made the first coordinate prime to that prime equal to one
modulo the power. The test used units up to sign, centered residues, offsets from
−1 through 1 and root coefficient rows from −3 through 3. For a survivor it
chose a fourth vector in the same box pairing with the doubled direction to two.
The counts called bases below refer to the pairs of auxiliary parameters c and l.
The reported `maxcap 74` supplies the required cap on H. The exit status alone
does not enforce it. A failure includes a nonnegative constant or final sum.

Source digest (SHA-256) for `line_relaxed.cpp`

```text
05216ca0e3ea7f3ae01954d1a57a82971a6d3d4f280329153a6910e05280f7d8
```

```text
directions 146 tasks 2496 threads 65
norm 1 tested 238502039 survivors 220
norm 2 tested 70316943 survivors 92
norm 3 tested 30851447 survivors 44
norm 5 tested 14399039 survivors 12
norm 6 tested 8540943 survivors 15
norm 7 tested 5215551 survivors 0
norm 9 tested 4115263 survivors 6
norm 10 tested 4085311 survivors 4
norm 11 tested 2917039 survivors 8
norm 13 tested 4404062 survivors 2
norm 14 tested 2202031 survivors 0
norm 15 tested 1546159 survivors 1
norm 17 tested 1394174 survivors 4
norm 18 tested 697087 survivors 2
norm 19 tested 1394174 survivors 4
norm 21 tested 440830 survivors 0
norm 22 tested 207871 survivors 0
norm 23 tested 207871 survivors 0
norm 25 tested 415742 survivors 0
norm 26 tested 415742 survivors 0
norm 27 tested 415742 survivors 3
norm 29 tested 415742 survivors 0
norm 30 tested 207871 survivors 0
norm 31 tested 415742 survivors 0
norm 33 tested 623613 survivors 0
norm 34 tested 415742 survivors 0
norm 35 tested 415742 survivors 1
norm 37 tested 623613 survivors 0
norm 38 tested 415742 survivors 0
norm 39 tested 415742 survivors 0
norm 41 tested 623613 survivors 0
norm 42 tested 415742 survivors 1
norm 43 tested 623613 survivors 1
norm 45 tested 623613 survivors 0
norm 46 tested 207871 survivors 0
norm 47 tested 415742 survivors 0
norm 49 tested 623613 survivors 0
norm 50 tested 415742 survivors 0
norm 51 tested 623613 survivors 2
norm 53 tested 10749 survivors 0
norm 54 tested 7166 survivors 0
norm 55 tested 10749 survivors 0
norm 57 tested 14332 survivors 0
norm 58 tested 7166 survivors 0
norm 59 tested 10749 survivors 1
norm 61 tested 14332 survivors 0
norm 62 tested 7166 survivors 0
norm 63 tested 10749 survivors 0
norm 65 tested 14332 survivors 0
norm 66 tested 10749 survivors 0
norm 67 tested 14332 survivors 1
norm 69 tested 14332 survivors 0
norm 70 tested 7166 survivors 0
norm 71 tested 7166 survivors 0
norm 73 tested 17915 survivors 0
norm 74 tested 10749 survivors 0
norm 75 tested 14332 survivors 0
norm 77 tested 14332 survivors 0
norm 78 tested 7166 survivors 0
norm 79 tested 10749 survivors 0
norm 81 tested 14332 survivors 0
norm 82 tested 10749 survivors 0
norm 83 tested 14332 survivors 1
overall 401483662 survivors 425
bases 1446436 checks 1116 maxcap 74 failures 0
```

## Section 4

The same transverse tests used the squared threshold 49/400, squared doubled
direction length at most 16, and the divisibility and size bounds in
`Section4SmallDirCheck`. The decisive field is `survivors 0`. A zero exit status
alone would allow a survivor with negative line signs. In both transverse
runs the norm column is the squared length of the undoubled direction.

Source digest (SHA-256) for `line_small3.cpp`

```text
1e247e95f3ea2bc2bdc759da9f77ab3b3630de01c0f5442ebd670f8b82b4d5a7
```

```text
directions 3 tasks 57 threads 1
norm 1 tested 4048321 survivors 0
norm 2 tested 1365860 survivors 0
norm 3 tested 699298 survivors 0
overall 6113479 survivors 0
bases 0 checks 0 maxcap 0 failures 0
```

## Section 5

The search used the pair bound 1100. The two principal runs covered orders
129–1000 and 1001–8999 with at least two distinct prime factors, largest prime
between 7 and 299, and repeated part below 150. A third run covered the
complement among qualifying orders. The programs retained both lift parities,
checked the exact distances after the optional screen, tested the roots, and
stopped on a nonnegative integer numerator. The second run resumed from
completed checkpoints. The independent count audit checked the partition
and totals. It did not recompute the signs.

The following SHA-256 digests identify the two search sources and the count audit.

```text
5681055f0b3e8c75aeb3cec6e317c1db20e3f4ec5d1d1210fe42555756656b5a  residual.cpp
bedd42977e5203b183e04939947dd6c9df64f10728c5e3c0964fee66151151cd  residual_supp.cpp
f34b5f32b4f9dc25fa83a734b7ca2b3dc8c2697a36a24947e37bd65958aed794  verify_residual.py
```

In these excerpts `tested` counts scored tuples with repetitions. The reported
upper values are maxima among **scored tuples only**. The final two integers in
each row are the attaining numerator and denominator.

```text
residual01 orders 629 raw 4201864255 tested 53505 upper -13191/160000 at 210 -8104550400 98304000000
residual02 orders 929 raw 1538899870673 tested 207759 upper -509739/3200000 at 1020 -83515637760 524288000000
residual03 orders 195 raw 12421670388 tested 27873 upper -21251/250000 at 150 -6963527680 81920000000
primes-0 orders 26 raw 1169487067 tested 5726 upper -83463/500000 at 144 -16409493504 98304000000
primes-1 orders 647 raw 42183180720 tested 92780 upper -251761/3000000 at 168 -8249704448 98304000000
primes-2 orders 990 raw 1151128242034 tested 171318 upper -13191/160000 at 210 -8104550400 98304000000
primes-3 orders 90 raw 361042495495 tested 19313 upper -1607973/10000000 at 1540 -158070177792 983040000000
all orders 1753 raw 1555523405316 tested 289137 upper -13191/160000 at 210 -8104550400 98304000000
PASS
```

Copyright (C) Dave Goel 2026–now. All rights reserved.
