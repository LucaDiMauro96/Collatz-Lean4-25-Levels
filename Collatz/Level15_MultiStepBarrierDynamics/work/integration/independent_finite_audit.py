#!/usr/bin/env python3
"""Independent exact audit for the finite accelerated-Collatz barrier claim."""
from __future__ import annotations
import argparse, csv, hashlib, json
from pathlib import Path

LIMIT = 65536
SEARCH_CAP = 10000

def size(n: int) -> int:
    return n.bit_length()

def popcount(n: int) -> int:
    return n.bit_count()

def bit_islands(n: int) -> int:
    return (n ^ (n >> 1)).bit_count()

def potential(n: int) -> int:
    return size(n) + popcount(n) + bit_islands(n)

def step(n: int) -> int:
    return n // 2 if n % 2 == 0 else (3*n + 1) // 2

def potential_bits(n: int) -> int:
    """Second implementation, using only the binary numeral and a transition count."""
    if n == 0:
        return 0
    b = bin(n)[2:]
    # n XOR (n >> 1), with a leading zero supplied to the shifted word.
    shifted = '0' + b[:-1]
    islands = sum(x != y for x, y in zip(b, shifted))
    return len(b) + b.count('1') + islands

def orbit(n: int, k: int) -> int:
    for _ in range(k):
        n = step(n)
    return n

def first_drop(n: int, cap: int = SEARCH_CAP):
    p0 = potential(n)
    x = n
    for k in range(1, cap + 1):
        x = step(x)
        p = potential(x)
        if p < p0:
            return k, x, p
    raise RuntimeError(f'no drop within {cap} steps for n={n}, P={p0}, last={x}')

def sha256(path: Path) -> str:
    h = hashlib.sha256()
    with path.open('rb') as f:
        for chunk in iter(lambda: f.read(1 << 20), b''):
            h.update(chunk)
    return h.hexdigest()

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--out', default='results')
    args = ap.parse_args()
    out = Path(args.out)
    out.mkdir(exist_ok=True)

    # Cross-check the two implementations exhaustively beyond the audit range.
    for n in range(1 << 20):
        assert potential(n) == potential_bits(n), n
    assert size(0) == 0 and potential(0) == 0

    all_path = out / 'earliest_drops_3_65535.csv'
    failures_path = out / 'c12_failures_3_65535.csv'
    max_ratio_n = None
    max_ratio_num = -1
    max_ratio_den = 1
    max_k = -1
    max_k_ns = []
    failure_count = 0
    first_failure = None
    last_failure = None
    failure_sizes = {}
    max_failure_ratio_n = None
    max_failure_ratio_num = -1
    max_failure_ratio_den = 1
    with all_path.open('w', newline='') as fa, failures_path.open('w', newline='') as ff:
        wa = csv.writer(fa)
        wf = csv.writer(ff)
        wa.writerow(['n','size','initial_P','first_drop_k','orbit_at_drop','P_at_drop','drop_amount'])
        wf.writerow(['n','size','initial_P','first_drop_k','orbit_at_drop','P_at_drop','drop_amount','c12_bound'])
        for n in range(3, LIMIT):
            k, x, p = first_drop(n)
            p0 = potential(n)
            s = size(n)
            wa.writerow([n,s,p0,k,x,p,p0-p])
            if k > max_k:
                max_k, max_k_ns = k, [n]
            elif k == max_k:
                max_k_ns.append(n)
            # Compare k/s > current maximum exactly, without floats.
            if k * max_ratio_den > max_ratio_num * s:
                max_ratio_n, max_ratio_num, max_ratio_den = n, k, s
            if k > 12*s:
                failure_count += 1
                first_failure = n if first_failure is None else first_failure
                last_failure = n
                failure_sizes[str(s)] = failure_sizes.get(str(s), 0) + 1
                wf.writerow([n,s,p0,k,x,p,p0-p,12*s])
                if k * max_failure_ratio_den > max_failure_ratio_num * s:
                    max_failure_ratio_n = n
                    max_failure_ratio_num, max_failure_ratio_den = k, s

    # Exact integer threshold: c valid iff c*s >= k for every row.
    least_c = (max_ratio_num + max_ratio_den - 1)//max_ratio_den
    invalid_for_least_minus_one = []
    valid_for_least = True
    with all_path.open(newline='') as f:
        for row in csv.DictReader(f):
            n,s,k = int(row['n']),int(row['size']),int(row['first_drop_k'])
            if k > least_c*s:
                valid_for_least = False
                raise AssertionError((n,s,k,least_c))
            if k > (least_c-1)*s:
                invalid_for_least_minus_one.append(n)
    assert valid_for_least

    # Independent targeted reproduction for n=31, including every candidate through 75.
    trace31 = []
    x = 31
    p0 = potential(x)
    for k in range(1, 15*size(31)+1):
        x = step(x)
        trace31.append({'k':k,'orbit':x,'P':potential(x),'drop':potential(x)<p0})
    assert all(not r['drop'] for r in trace31[:61])
    assert trace31[61] == {'k':62,'orbit':10,'P':10,'drop':True}
    trace31_path = out / 'n31_candidates_through_75.json'
    trace31_path.write_text(json.dumps(trace31, indent=2) + '\n')

    summary = {
        'definitions': {
            'size':'n.bit_length() (Nat.size for nonnegative n)',
            'popCount':'n.bit_count()',
            'bitIslands':'(n XOR (n >> 1)).bit_count()',
            'barrierPotential':'size + popCount + bitIslands',
            'acceleratedStep':'n//2 if even else (3*n+1)//2',
            'first_drop':'least positive k with P(orbit(n,k)) < P(n)'
        },
        'range': {'min_n':3,'max_n_exclusive':LIMIT,'count':LIMIT-3},
        'search_cap':SEARCH_CAP,
        'cross_check': {'potential_implementations_equal_through_n_exclusive':1<<20},
        'c12': {
            'valid': failure_count == 0,
            'failure_count':failure_count,
            'first_failure':first_failure,
            'last_failure':last_failure,
            'failure_counts_by_size':failure_sizes,
            'max_failure_ratio': {'n':max_failure_ratio_n,'k':max_failure_ratio_num,'size':max_failure_ratio_den}
        },
        'n31': {'size':5,'initial_P':p0,'no_drop_through_k':61,'c12_bound':60,
                'first_drop_k':62,'orbit_at_drop':10,'P_at_drop':10},
        'maximum_first_drop': {'k':max_k,'n_values':max_k_ns},
        'maximum_k_over_size': {'n':max_ratio_n,'k':max_ratio_num,'size':max_ratio_den,
                                'decimal':max_ratio_num/max_ratio_den},
        'least_integer_c_for_this_range':least_c,
        'c_minus_1_failure_count':len(invalid_for_least_minus_one),
        'c_minus_1_failures':invalid_for_least_minus_one,
        'scope_warning':'Finite audit only. This asserts no uniform/global drift and no Collatz convergence.',
        'files': {}
    }
    for path in [all_path,failures_path,trace31_path]:
        summary['files'][path.name] = {'bytes':path.stat().st_size,'sha256':sha256(path)}
    summary_path = out / 'audit_summary.json'
    summary_path.write_text(json.dumps(summary, indent=2) + '\n')
    print(json.dumps(summary, indent=2))

if __name__ == '__main__':
    main()
