"""Run all finite checks with the standard library on a single interpreter thread."""

import os

from verify_counterexamples import run as counterexamples
from verify_sweeps_and_partition import run as sweeps
from verify_transport_barriers import run as barriers


def main():
    if not __debug__:
        raise SystemExit("Run the verification with Python assertions enabled.")
    os.environ.setdefault("OMP_NUM_THREADS", "1")
    for title, check in (
        ("Hub assignments and clique orbits", counterexamples),
        ("Ranked sweeps and palette bounds", sweeps),
        ("Transport obstructions", barriers),
    ):
        print(title)
        check()
    print("All finite checks passed.")


if __name__ == "__main__":
    main()
