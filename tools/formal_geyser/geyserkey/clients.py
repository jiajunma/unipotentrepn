"""One external, tool-free Lean translation per attempt. Never log a CLI transcript."""

from functools import lru_cache
import http.client
import socket
import ssl
import json
import os
import re
import signal
import stat
import subprocess
import sys
import tempfile
import time
from pathlib import Path

HOME = Path.home()
CX = HOME / ".local/bin/codex-slurm"
KIMI = HOME / ".local/lib/kimi-hpc/kimi"
KEY = HOME / ".config/kimi-hpc/api-key"
HOST = "api.moonshot.cn"
KMODEL = "kimi-k3.2-flash"
EFFORT = {"kimi": "max", "codex-kimi": "xhigh"}
SENSITIVE = re.compile(
    r"(?i)bearer\s+\S{10,}|sk-[\w-]{16,}|https?://[^/\s]+:[^/\s]+@|"
    r"-----BEGIN (?:RSA |OPENSSH )?PRIVATE KEY|(?:api[_-]?key|token|password)\s*[:=]\s*\S{8,}"
)


def private_key_file():
    st = KEY.lstat()
    parent = KEY.parent.lstat()
    return (
        stat.S_ISREG(st.st_mode)
        and stat.S_ISDIR(parent.st_mode)
        and st.st_uid == parent.st_uid == os.getuid()
        and not (st.st_mode | parent.st_mode) & 0o077
        and 1 <= st.st_size <= 4096
    )


def codex_api():
    # The site installs this shared CLI as a symlink. Use the audited native ELF,
    # never a shell wrapper that also installs the login host's proxy settings.
    sys.path.insert(0, str(CX.resolve(strict=True).parent))
    import codex_slurm
    import worker

    return codex_slurm, worker


def allocation():
    host = socket.gethostname().split(".")[0]
    if (not os.environ.get("SLURM_JOB_ID", "").isdigit()
            or os.environ.get("SLURM_JOB_PARTITION") != "cpu"
            or not re.fullmatch(r"cu[0-9]+", host)
            or host != os.environ.get("SLURMD_NODENAME")
            or any(v for k, v in os.environ.items() if k.lower().endswith("_proxy"))):
        raise ValueError("clean_cpu_allocation_required")
    return min(len(os.sched_getaffinity(0)), int(os.environ["SLURM_CPUS_PER_TASK"]))


def kimi_preflight():
    allocation()
    _, site = codex_api()
    site.site_proxy()
    connection = http.client.HTTPSConnection(*site.SITE_ADDRESS, timeout=12,
                                              context=ssl.create_default_context())
    connection.set_tunnel(HOST, 443)
    try:
        connection.connect()
        return "tls_ok"
    except (OSError, http.client.HTTPException):
        return "tls_failed"
    finally:
        connection.close()


def configuration(kind, root, env, codex):
    """Only the model client receives site variables. Tool and model homes are empty."""
    model = KMODEL
    if kind not in ("kimi", "codex-kimi"):
        raise ValueError("unknown_client")
    if EFFORT.get(kind) != ("max" if kind == "kimi" else "xhigh"):
        raise ValueError("maximum_effort_required")
    if kind == "kimi":
        env["KIMI_CODE_HOME"] = str(root)
        env["KIMI_CODE_DISABLE_TELEMETRY"] = "1"
        (root / "config.toml").write_text(f"""default_model = "{model}"
[providers.moonshot]
type = "kimi"
base_url = "https://{HOST}/v1"
api_key_env = "HPC_MOONSHOT_KEY"
[models."{model}"]
provider = "moonshot"
model = "{model}"
max_context_size = 262144
capabilities = ["thinking", "always_thinking", "tool_use"]
support_efforts = ["max"]
default_effort = "{EFFORT[kind]}"
[thinking]
enabled = true
effort = "{EFFORT[kind]}"
[loop_control]
max_attempts_per_step = 1
max_steps_per_turn = 1
""")
        agent = root / "translate.md"
        agent.write_text(
            "---\nname: translate\ndescription: Translate supplied proofs to Lean\n"
            "tools: []\nsubagents: []\n---\n"
            "Translate the supplied proof into Lean 4. Do not invent missing mathematics. "
            "Output only the requested code or NEEDS_GPT.\n"
        )
        return [str(KIMI), "--agent-file", str(agent), "-m", model,
                "-p", "--stdin", "--output-format", "stream-json"]
    env["CODEX_HOME"] = str(root)
    env["CODEX_SQLITE_HOME"] = str(root)
    (root / "config.toml").write_text(f"""model = "{model}"
model_provider = "moonshot_kimi"
model_reasoning_effort = "{EFFORT[kind]}"
approval_policy = "never"
allow_login_shell = false
web_search = "disabled"
check_for_update_on_startup = false
[model_providers.moonshot_kimi]
name = "Kimi"
base_url = "https://{HOST}/v1"
env_key = "HPC_MOONSHOT_KEY"
wire_api = "responses"
request_max_retries = 0
stream_max_retries = 0
[analytics]
enabled = false
[features]
shell_tool = false
code_mode = false
shell_snapshot = false
multi_agent = false
multi_agent_v2 = false
plugins = false
apps = false
[shell_environment_policy]
inherit = "none"
""")
    return [str(codex), "exec", "--ephemeral", "--sandbox", "read-only", "--json",
            "--no-subagents", "--no-read-memories", "--skip-git-repo-check", "-"]


def usage(data):
    """Keep missing counters null. Both APIs include cached tokens in input totals."""
    def nonneg(*values):
        return next((x for x in values if type(x) is int and x >= 0), None)

    detail = data.get("input_tokens_details") or data.get("prompt_tokens_details") or {}
    generated = data.get("output_tokens_details") or data.get("completion_tokens_details") or {}
    return dict(
        reasoning_tokens=nonneg(data.get("reasoning_output_tokens"), generated.get("reasoning_tokens")),
        input_tokens=nonneg(data.get("input_tokens"), data.get("prompt_tokens")),
        cached_tokens=nonneg(data.get("cached_input_tokens"), detail.get("cached_tokens"),
                             data.get("cached_tokens")),
        write_tokens=nonneg(data.get("cache_write_input_tokens")),
        output_tokens=nonneg(data.get("output_tokens"), data.get("completion_tokens")),
    )


def kimi_usage(root):
    # One tool-free step per turn. A bucket absent from a completed wire
    # event is zero. Missing or ambiguous events provide no counters.
    events = []
    for path in root.rglob("wire.jsonl"):
        with path.open("rb") as stream:
            for line in stream:
                envelope = json.loads(line)
                record = envelope.get("event", envelope)
                if "step" in record and record.get("usage") and "finishReason" in record:
                    events.append(record)
    if len(events) != 1:
        return {}
    step = events[0]
    data = step["usage"]
    if not set(data) <= {"inputOther", "inputCacheRead", "inputCacheCreation", "output"}:
        return {}
    if not all(type(v) is int and v >= 0 for v in data.values()) or "output" not in data:
        return {}
    cached, writes = data.get("inputCacheRead", 0), data.get("inputCacheCreation", 0)
    return dict(input_tokens=data.get("inputOther", 0) + cached + writes, cached_tokens=cached,
                write_tokens=writes, output_tokens=data["output"],
                first_token_ms=step.get("llmFirstTokenLatencyMs"))


def parse_events(kind, raw):
    answer, metrics, completed, started = "", {}, False, False
    notices = 0
    for line in raw.splitlines():
        event = json.loads(line)
        if not isinstance(event, dict):
            raise ValueError("invalid_event")
        if event.get("usage"):
            metrics = usage(event["usage"])
        if kind == "kimi":
            if event.get("role") == "tool" or event.get("tool_calls"):
                raise ValueError("tool_use")
            if event.get("role") == "assistant" and isinstance(event.get("content"), str):
                answer = event["content"]
            if event.get("type") == "session.resume_hint":
                completed = True
        elif event.get("type") == "turn.started":
            started = True
        elif event.get("type") == "item.completed":
            item = event["item"]
            if item.get("type") == "agent_message":
                answer = item.get("text", "")
            elif not started and item.get("type") == "error":
                notices += 1
            elif item.get("type") not in ("reasoning", "plan_update"):
                raise ValueError("unexpected_item")
        elif event.get("type") == "turn.completed" and started:
            completed = True
        elif event.get("type") == "turn.failed":
            raise ValueError("turn_failed")
    if not completed or not answer.strip() or len(answer) > 32768 or SENSITIVE.search(answer):
        raise ValueError("bad_answer")
    return answer.strip(), dict(metrics, startup_notices=notices)


def moonshot(kind, prompt, timeout):
    allocation()
    cx, site = codex_api()
    result = dict(model=KMODEL, transport="official_proxy", provider=HOST, complete=False,
                  requested_effort=EFFORT[kind])
    if not private_key_file():
        return dict(result, error="key_permissions")
    with tempfile.TemporaryDirectory(prefix="fgkey-client-", dir="/tmp") as name:
        base = Path(name)
        root = base / "config"
        root.mkdir(mode=0o700)
        env = dict(HOME=name, PATH="/usr/bin:/bin", LANG="C.UTF-8", TMPDIR=name,
                   XDG_CACHE_HOME=name, TOKIO_WORKER_THREADS="1", RAYON_NUM_THREADS="1",
                   OPENBLAS_NUM_THREADS="1", OMP_NUM_THREADS="1", BUN_INSTALL_CACHE_DIR=name)
        cmd = configuration(kind, root, env, cx.native())
        version = subprocess.run([cmd[0], "--version"], cwd=name, env=env,
                                 capture_output=True, timeout=45)
        ver = re.fullmatch(rb"(?:codex-cli )?([\d.]+)\s*", version.stdout)
        if not ver or version.returncode:
            return dict(result, error="cli_version")
        result["version"] = ver[1].decode()
        env.update(site.site_proxy())
        env["HPC_MOONSHOT_KEY"] = KEY.read_text().strip()
        result["generation_started"] = time.time()
        started = time.monotonic()
        with subprocess.Popen(cmd, cwd=name, env=env, start_new_session=True,
                              stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                              stderr=subprocess.PIPE) as proc:
            try:
                stdout, stderr = proc.communicate(prompt.encode(), timeout=timeout)
            except subprocess.TimeoutExpired:
                os.killpg(proc.pid, signal.SIGKILL)
                proc.communicate()
                return dict(result, error="timeout", generation_s=time.monotonic() - started)
        result.update(generation_s=time.monotonic() - started, exit=proc.returncode, tool_calls=0)
        if proc.returncode:
            return dict(result, error=site.failure_reason(stderr, stdout))
        try:
            answer, metrics = parse_events(kind, stdout)
            if kind == "kimi":
                metrics.update(kimi_usage(root))
        except (ValueError, KeyError, AttributeError, TypeError):
            return dict(result, error="protocol")
        if env["HPC_MOONSHOT_KEY"] in answer:
            return dict(result, error="sensitive")
        return dict(result, complete=True, reply_observed=True, answer=answer, **metrics)


@lru_cache(maxsize=1)
def short_queue(python):
    """Use the optional short CPU service when supported by this site client."""
    allocation()
    p = subprocess.run([python, "-I", "-B", str(CX), "plan", "--help"],
                       capture_output=True, timeout=30)
    return ("--qos", "cpu-short") if p.returncode == 0 and b"cpu-short" in p.stdout else ()


def codex(prompt, directory, task_id, python, group, timeout):
    """Use the existing site runner and verify its independent Slurm receipt."""
    from .queue import require, save

    allocation()
    env = dict(HOME=str(HOME), PATH="/usr/bin:/bin", USER=HOME.name, LANG="C.UTF-8")

    def call(*args, data=None):
        p = subprocess.run([python, "-I", "-B", str(CX), *args], input=data,
                           capture_output=True, text=True, env=env, timeout=60)
        require(p.returncode == 0 or (args[0] == "result" and p.stdout), "site_" + args[0])
        return json.loads(p.stdout)

    # Give the worker a private empty project. Only the gated prompt is sent.
    work = directory / ("empty-" + task_id)
    work.mkdir(mode=0o700)
    meta = directory / (task_id + ".codex.json")
    plan = call("plan", *short_queue(python), "--mode", "site", "--group", group, "--children", "0",
                "--clash", "--minutes", str(max(3, (timeout + 119) // 60)), "--cpus", "1",
                "-P", str(work), "-", data=prompt)
    req = plan["request"]
    result = dict(model=plan["model"], request=req, complete=False, requested_qos=plan.get("qos"),
                  provider="openai", transport="official_proxy_clash")
    require(re.fullmatch(r"gpt-[\w.-]+", result["model"]), "expected_gpt")
    save(meta, result)
    result["site_submitted"] = time.time()
    before = time.monotonic()
    job = call("submit", req, "--site-proxy")["job"]
    result["model_job"] = job
    save(meta, result)
    while True:
        status = call("status", req)
        if status["state"] not in ("RUNNING", "PENDING", "UNCONFIRMED", "CONFIGURING", "COMPLETING"):
            break
        time.sleep(5 if time.monotonic() - before < 45 else 10)
    receipt = call("result", req)
    worker = receipt.get("worker", {})
    result.update(exit=worker.get("cli_exit"), version=worker.get("version"),
                  model_job_state=receipt["state"], model_node=worker.get("node"),
                  model_job_s=receipt.get("slurm", {}).get("seconds"),
                  tool_calls=worker.get("tool_calls"), **usage(worker),
                  external_turn_completed=bool(receipt.get("external_turn_completed")),
                  children=receipt.get("children"), children_with_reply=worker.get("children_with_reply"),
                  model_job_exit=receipt.get("slurm", {}).get("exit"),
                  model_job_verified=bool(receipt.get("verified")))
    if "ended" in worker:
        result["generation_started"] = worker.get("phases", {}).get("running_codex", worker["started"])
        result["generation_s"] = worker["ended"] - result["generation_started"]
    if (not receipt.get("verified") or not receipt.get("external_turn_completed")
            or receipt.get("children") != 0 or receipt.get("slurm", {}).get("job") != job
            or worker.get("tool_calls") != 0 or worker.get("model") != result["model"]
            or not receipt.get("answer") or SENSITIVE.search(receipt["answer"])):
        return dict(result, error=worker.get("error", "unverified_site_turn"))
    work.rmdir()
    return dict(result, complete=True, reply_observed=True, answer=receipt["answer"].strip())
