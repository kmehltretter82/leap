"""Retry only an unassigned Mac job from the latest manual release build on one Lean line."""
from datetime import datetime, timedelta, timezone
import json
import subprocess
import sys

WEEK = timedelta(days=7)
MAC_STEPS = {"Rust checks and bindings", "Lean core from source", "Mathlib from source"}


def api(endpoint, *args):
    return json.loads(subprocess.check_output(
        ["gh", "api", "repos/{owner}/{repo}/" + endpoint, *args], text=True) or "{}")


def timestamp(value):
    return datetime.fromisoformat(value.replace("Z", "+00:00"))


def eligible(run, now):
    return (run["event"] == "workflow_dispatch" and run["head_branch"] == "main"
            and run["status"] == "completed" and run["conclusion"] in ("failure", "cancelled")
            and timedelta() <= now - timestamp(run["created_at"]) < WEEK
            and 1 <= run["run_attempt"] <= 28)


def latest(workflow):
    runs = api(f"actions/workflows/{workflow}/runs?branch=main&event=workflow_dispatch&per_page=1")
    return next(iter(runs["workflow_runs"]), None)


def candidate(run):
    # A specific-job rerun keeps successful prerequisite jobs and their artifacts.
    jobs = api(f"actions/runs/{run['id']}/attempts/{run['run_attempt']}/jobs?per_page=100")["jobs"]
    failed = [j for j in jobs if j["conclusion"] not in ("success", "skipped")]
    if len(failed) != 1:
        return None
    job, = failed
    if (job["conclusion"] != "cancelled" or job["runner_id"] != 0 or job["steps"] != []
            or job["labels"] != ["macos-15"] or job["name"].split(" / ")[-1] not in MAC_STEPS):
        return None
    notices = api(f"check-runs/{job['id']}/annotations?per_page=100")
    messages = [a["message"].lower() for a in notices]
    if (any("not acquired by runner of type hosted" in m for m in messages)
            and any("capacity constraints" in m and "macos arm64" in m for m in messages)):
        return job["id"]
    return None


def main(workflow):
    run = latest(workflow)
    if not run or not eligible(run, datetime.now(timezone.utc)):
        print("No recent manual run needs a retry.")
        return
    job = candidate(run)
    if not job:
        print("No unassigned job with a confirmed Mac capacity cancellation.")
        return
    # Another dispatch or manual rerun supersedes this attempt.
    current = latest(workflow)
    if (current and current["id"] == run["id"] and current["run_attempt"] == run["run_attempt"]
            and eligible(current, datetime.now(timezone.utc))):
        print(f"Retrying Mac job {job} from run {run['id']}, attempt {run['run_attempt']}")
        api(f"actions/jobs/{job}/rerun", "--method", "POST")


if __name__ == "__main__":
    if len(sys.argv) != 2 or sys.argv[1] not in ("mac-435.yml", "mac-434.yml", "mac-433.yml"):
        raise SystemExit("Expected the name of a Mac release workflow")
    main(sys.argv[1])
