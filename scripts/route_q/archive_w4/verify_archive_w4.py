"""Run the five companion audits in dependency order."""

from pathlib import Path
import subprocess
import sys


AUDITS = (
    "verify_prime_paths.py",
    "semiprime_graph_audit.py",
    "semiprime_cross_b_layers.py",
    "semiprime_cross_large_b.py",
    "semiprime_common_cell_audit.py",
)


def main() -> int:
    directory = Path(__file__).resolve().parent
    for index, script in enumerate(AUDITS, start=1):
        print(f"[{index}/{len(AUDITS)}] {script}", flush=True)
        result = subprocess.run([sys.executable, "-B", script], cwd=directory)
        if result.returncode != 0:
            print(f"{script} exited with status {result.returncode}.", file=sys.stderr)
            return result.returncode

    print(f"All {len(AUDITS)} archive audits passed.", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
