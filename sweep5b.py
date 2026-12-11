import numpy as np, random, time
from sweep5 import make_mask, lc_counts, random_code, sweep

rng = random.Random(777)
t0 = time.time()
for (n, rz, rx, nc, vl) in [(9,7,1,150,0),(9,6,2,150,0),(9,7,2,100,0),
                            (10,8,1,100,0),(10,7,2,100,0),(10,8,2,80,0),
                            (11,9,1,60,0),(11,8,2,60,0),(11,9,2,40,0),
                            (12,9,2,30,0),(12,10,1,30,0),(12,9,3,20,0),(12,8,3,20,0)]:
    got, vc, vcase, tot, ex = sweep(rng, n, rz, rx, nc, vl)
    exs = f"; 1-й пример: v={ex[0]:b}, A={ex[1]:b}" if ex else ""
    print(f"n={n} r_Z={rz} r_X={rx}: кодов {got}, с cubic_only {vc}, "
          f"случаев (v,A) {vcase}/{tot}{exs}  [{time.time()-t0:.0f}s]", flush=True)
