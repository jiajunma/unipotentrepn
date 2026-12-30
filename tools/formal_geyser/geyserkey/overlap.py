"""Hand a reviewed packet to the CPU allocation that built its imports."""

import time

from .queue import digest, locked, read, require, save


MAX_IDLE = 120


def release(prepare, generation, review, exclude, reviewed_at):
    """The approval can select candidates, never change the build or its driver."""
    return dict(prepare, phase="verify", prepare=digest(prepare), generation=generation,
                review=review, exclude=exclude, reviewed_at=reviewed_at)


def check_release(run, prepare, order, job):
    require(prepare["phase"] == "prepare" and prepare["run"] == run.name
            and read(run / "prepare.job") == read(run / "verify.job") == {"job": job}
            and order == release(prepare, order["generation"], order["review"],
                                 order["exclude"], order["reviewed_at"]),
            "Changed preparation or approval")


def wait_for_review(run, prepare, job, remaining):
    """Close under the same lock as the submitter. A late approval must start cold."""
    # Leave time for the candidate checks and receipt. No scheduler polling here.
    limit = min(MAX_IDLE, max(0, remaining - 60))
    deadline = time.monotonic() + limit
    save(run / "prepare.ready", {"ready": time.time(), "idle_limit_s": limit})
    generated = run / "generate.json"
    pending = True
    while True:
        # Read a completed generation at most once. An empty receipt can end
        # the wait early, but a nonempty one cannot authorize a check.
        empty = False
        if pending and generated.is_file():
            pending = False
            empty = not any("source" in row for row in read(generated)["rows"])
        if (run / "verify.order").exists() or time.monotonic() >= deadline or empty:
            with locked(run):
                if (run / "verify.order").exists():
                    order = read(run / "verify.order")
                    check_release(run, prepare, order, job)
                    return order
                save(run / "prepare.closed", {"closed": time.time()})
                return None
        time.sleep(min(2, max(0, deadline - time.monotonic())))
