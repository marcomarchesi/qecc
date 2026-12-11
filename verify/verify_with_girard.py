#!/usr/bin/env python3
"""Cross-check all 63 stabilizer files (d = 5, 6, 7) directly against Marin Girard's unmodified
verify/certify_distance.py (https://github.com/MarinAndreGirard/qubit-stabilizer-codes-2026).

Usage:
  python3 verify/verify_with_girard.py --girard-script /path/to/verify/certify_distance.py [--pure-python-shim] [--d 5|6|7]
"""
import argparse
import glob
import importlib.util
import os
import re
import sys
import time
import types


def install_numba_shim():
    numba_mod = types.ModuleType("numba")

    def njit(*args, **kwargs):
        if len(args) == 1 and callable(args[0]) and not kwargs:
            return args[0]
        return lambda fn: fn

    numba_mod.njit = njit
    numba_mod.prange = range
    numba_mod.get_num_threads = lambda: 1
    numba_mod.set_num_threads = lambda n: None
    numba_mod.set_parallel_chunksize = lambda n: None
    numba_mod.__version__ = "pure-python-shim"
    sys.modules["numba"] = numba_mod


def main():
    ap = argparse.ArgumentParser(description="Verify codes with Marin Girard's unmodified certify_distance.py")
    ap.add_argument("--girard-script", required=True, help="Path to Marin Girard's verify/certify_distance.py")
    ap.add_argument("--pure-python-shim", action="store_true", help="Use pure-Python numba shim if numba is unavailable")
    ap.add_argument("--d", type=int, choices=[5, 6, 7], help="Optional filter by distance d (default: all 63 codes)")
    args = ap.parse_args()

    if args.pure_python_shim:
        install_numba_shim()

    spec = importlib.util.spec_from_file_location("girard_certify_distance", args.girard_script)
    gcd = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(gcd)

    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    files = sorted(glob.glob(os.path.join(root, "codes", "stabilizers", "*.txt")))
    if args.d is not None:
        files = [f for f in files if f"_d{args.d:02d}.txt" in f]
    assert files, "No stabilizer files found in codes/stabilizers/"

    t0 = time.time()
    passed = 0
    for idx, path in enumerate(files, 1):
        m = re.search(r"_d(\d+)\.txt$", path)
        d = int(m.group(1))
        res = gcd.certify(path, d, 4.0, 1, log=lambda s: None)
        ok = (
            res["passed"]
            and res["enumerated_ball"] == res["expected_ball"]
            and res["enumerated_shell"] == res["expected_shell"]
            and res["low_weight_stabilizers"] == 0
        )
        passed += int(ok)
        print(
            f"[{idx:2d}/{len(files)}] {os.path.basename(path)} | passed={res['passed']} | "
            f"verdict={res['verdict']} | ball={res['enumerated_ball']:,d} shell={res['enumerated_shell']:,d} | "
            f"low_wt_stabs={res['low_weight_stabilizers']}",
            flush=True,
        )
        assert ok, f"Failed on {path}: {res}"

    print(f"\nALL {passed}/{len(files)} CODES PASSED GIRARD'S UNMODIFIED certify_distance.py in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
