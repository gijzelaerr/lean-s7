"""Run TLC on every model in this directory and compare with the expected outcome.

usage: python tla/check.py TLA2TOOLS_JAR

Each configuration listed with no invariant must pass. Each one listed with an invariant
records python-snap7 behaviour that TLC finds and that tla/trace/ replays against
python-snap7 itself; TLC must still report exactly that invariant violated, so the model
keeps its power to find it.
"""

import pathlib
import re
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent

# config file -> (module, invariant TLC must report violated, or None for a pass)
MODELS = {
    "Replay.cfg": ("Replay", None),
    "ReplayBug.cfg": ("Replay", "NoReplayOverwrite"),
    "AsyncClient.cfg": ("AsyncClient", None),
    "AsyncClientStale.cfg": ("AsyncClient", "StaleOnlyWhenLost"),
    "Transfer.cfg": ("Transfer", None),
    "TransferBug.cfg": ("Transfer", "EndedOrClosed"),
    "Partner.cfg": ("Partner", None),
    "PartnerHonest.cfg": ("Partner", None),
    "PartnerBug.cfg": ("Partner", "DoneMeansDelivered"),
}


def run(jar: str, config: str, module: str) -> str:
    result = subprocess.run(
        [
            "java",
            "-XX:+UseParallelGC",
            "-cp",
            jar,
            "tlc2.TLC",
            "-workers",
            "auto",
            "-cleanup",
            "-metadir",
            str(HERE / "states"),
            "-config",
            config,
            module,
        ],
        cwd=HERE,
        capture_output=True,
        text=True,
        check=False,
    )
    return result.stdout + result.stderr


def main() -> int:
    jar = sys.argv[1]
    on_disk = {path.name for path in HERE.glob("*.cfg")}
    failures = sorted(on_disk - set(MODELS))
    for name in failures:
        print(f"FAIL: {name} is not listed in check.py")
    for config, (module, expected) in MODELS.items():
        output = run(jar, config, module)
        violated = re.findall(
            r"Error: (?:Invariant|Temporal property) (\w+) (?:is|was) violated", output
        )
        passed = "Model checking completed. No error has been found." in output
        if expected is None and passed:
            print(f"ok: {config}")
        elif expected is not None and violated == [expected]:
            print(f"ok: {config} finds the recorded behaviour ({expected} violated)")
        else:
            failures.append(config)
            print(
                f"FAIL: {config}: expected {'a pass' if expected is None else expected + ' violated'}"
            )
            print(output[-3000:])
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
