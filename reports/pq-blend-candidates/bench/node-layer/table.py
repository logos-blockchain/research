"""Median per benchmark, per run, from the divan output of the node benchmark.

usage: node-layer-table.py results/node-layer-m3-*.txt
"""
import re
import sys

COLS = ["kem_encapsulate", "kem_decapsulate", "x25519_shared_key",
        "sender_encapsulate_three_layers", "relay_verify_public_header",
        "node_decapsulate_not_the_receiver", "node_decapsulate_receiver",
        "node_decapsulate_receiver_last_layer", "node_verify_and_decapsulate_receiver"]
UNIT = {"ns": 1e-3, "µs": 1.0, "ms": 1e3}

print(f"{'run':<40}{'bytes':>6} " + " ".join(f"{c[:11]:>11}" for c in COLS))
for path in sorted(sys.argv[1:]):
    text = open(path, encoding="utf-8").read()
    size = re.search(r"message (\d+) B", text).group(1)
    medians, current = {}, None
    for line in text.split("\n"):
        m = re.match(r"[├╰]─ (\S+)\s*(.*)", line)
        if m:
            current, line = m.group(1), m.group(2)
        cells = [c.strip() for c in line.split("│")]
        if current and current not in medians and len(cells) >= 4 and re.match(r"[\d.]+ (ns|µs|ms)$", cells[2]):
            value, unit = cells[2].split()
            medians[current] = float(value) * UNIT[unit]
    name = path.split("node-layer-m3-")[-1].removesuffix(".txt")
    print(f"{name:<40}{size:>6} " + " ".join(f"{medians.get(c, float('nan')):>11.1f}" for c in COLS))
