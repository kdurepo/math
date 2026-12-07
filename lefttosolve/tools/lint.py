#!/usr/bin/env python3
"""Static gate for the lefttosolve verification artifact.

Derived from `tools/lint.py` of lefttosolve2/open-math-agents (the upstream
submission gate). The point of that gate is that Lean can run arbitrary code
while it compiles, so a submitted file must not be able to touch the runner or
forge its own verdict: everything that can execute code at compile time is
refused outright.

Usage:  python3 -I tools/lint.py <file> [--mode pvsnp|core]

Prints JSON {ok, file, mode, errors}. Exit code 0 only if ok.

Modes
  pvsnp  the assembled P vs NP artifact: must open with the pinned
         formal-conjectures import, must state the target only in the honest
         conditional forms, must not declare the unconditional `OMA.disproof`.
  core   a standalone pure-Lean-core support file (no imports, no target).

One documented deviation from upstream, and only one (see README.md):
upstream requires exactly one `theorem OMA.disproof : ¬ (type_of% @...) := ...`.
P vs NP is open, so that shape is only reachable with `sorry` or a custom
`axiom`; this gate requires the conditional statements instead and rejects the
unconditional one.
"""
import json
import re
import sys

path = sys.argv[1]
rel = path.replace("\\", "/").split("/")[-1]
mode = "pvsnp"
if "--mode" in sys.argv:
    mode = sys.argv[sys.argv.index("--mode") + 1]
errors = []
out = {"file": rel, "mode": mode}

TARGET = "ComplexityTheory.P_ne_NP"
FIRST_IMPORT = "import FormalConjectures.Millennium.PvsNP"

# Conditional statements the artifact must contain (whitespace-normalised).
REQUIRED_PVSNP = [
    "theorem conditional_disproof_projected_certificate : "
    "ProjectedUniformCertificate \u2192 \u00ac (type_of% @" + TARGET + ") :=",
    "theorem conditional_disproof_positive_conditions : "
    "(PositiveA \u2227 PositiveB \u2227 PositiveC) \u2192 \u00ac (type_of% @" + TARGET + ") :=",
    "theorem conditional_disproof_summary : "
    "(ProjectedUniformCertificate \u2228 (PositiveA \u2227 PositiveB \u2227 PositiveC)) \u2192 "
    "\u00ac (type_of% @" + TARGET + ") :=",
]
# Structural results audited by the workflow.
REQUIRED_STRUCTURAL = [
    "forbidden_overlap_recurrence",
    "forbidden_intersection_exact",
    "existence_iff_noncoverage",
]


def strip_comments(s):
    """Text Lean compiles, minus comments (upstream: \u00abquotations\u00bb and strings are kept)."""
    res, i, n, depth = [], 0, len(s), 0
    while i < n:
        if depth == 0 and s[i] == "\u00ab":
            j = s.find("\u00bb", i + 1)
            if j < 0:
                errors.append("unterminated \u00ab...\u00bb identifier")
                return "".join(res)
            res.append(s[i:j + 1])
            i = j + 1
            continue
        if depth == 0 and s[i] == '"':
            j = i + 1
            while j < n and s[j] != '"':
                j += 2 if s[j] == "\\" else 1
            if j >= n:
                errors.append("unterminated string literal")
                return "".join(res)
            res.append(s[i:j + 1])
            i = j + 1
            continue
        if depth == 0 and s.startswith("--", i):
            j = s.find("\n", i)
            i = n if j < 0 else j
            continue
        if s.startswith("/-", i):
            depth += 1
            i += 2
            continue
        if depth and s.startswith("-/", i):
            depth -= 1
            i += 2
            continue
        if depth == 0:
            res.append(s[i])
        i += 1
    if depth:
        errors.append("unterminated block comment")
    return "".join(res)


raw = open(path, "rb").read()
try:
    src = raw.decode("utf-8")
except UnicodeDecodeError:
    src = ""
    errors.append("file is not UTF-8")
code = strip_comments(src)

# ---- rules shared by every file ------------------------------------------------
if '"' in code:
    errors.append("no double-quote characters (string literals) allowed")
if "\u0000" in code:
    errors.append("NUL byte")

BANNED = [
    r"\bsorry\b", r"\badmit\b", r"\baxiom\b", r"\baxioms\b", r"\bnative_decide\b", r"\bunsafe\b", r"\bpartial\b",
    r"\bopaque\b", r"\bimplemented_by\b", r"\bextern\b", r"\bmacro\w*", r"\bsyntax\w*", r"\belab\w*", r"\bnotation\w*",
    r"\binfix[lr]?\b", r"\bprefix\b", r"\bpostfix\b", r"\binitialize\b", r"\bbuiltin_initialize\b",
    r"\brun_(cmd|elab|meta|tac)\w*", r"(?m)^run_\w+", r"\bin\s+run_\w+", r"\bby_elab\b", r"\battribute\b", r"\bdeclare_\w+",
    r"\bmeta\b", r"\bIO\b", r"\bd?simproc\w*", r"\bregister_\w+",
    r"\baddDecl\w*", r"\bwithOptions\b", r"\bskipKernel\w*", r"\bdebug\.", r"\bsorryAx\b",
    r"\b(Base|E)IO\b", r"\bunsafe\w*IO\b", r"MessageData", r"\b(MonadLog|logMessage)\b",
    r"\b(CommandElabM|CoreM|TermElabM|MetaM|TacticM)\b",
    r"\b(Repr|ToString|ToFormat)\s*\(?\s*((List|Array)\s*\(?\s*)?(Lean\.)?Name\b",
    r"\bexport\b[^()]*\u00ab", r"\bexport\b[^()]*\([^)]*(\u00ab|\b(solution|disproof|main)\b)",
    r"\bdbg\w*", r"\b(reduceBool|reduceNat|ofReduceBool|ofReduceNat|trustCompiler)\b", r"\bElab\.",
    r"\bLean\.(Elab|Meta|Compiler|Environment|IR|ofReduceBool|trustCompiler)", r"\bdecide\s*:=\s*true", r"\bimport\s+Lean\b",
    r"#(eval|print|check|reduce|exit|guard|help|lint|find|synth|where|show|time|output|widget|html|norm_num|simp|conv|"
    r"parse|test|explode|long_names|search|loogle|leansearch|moogle|import|min_imports|unused|sample|allow|define|stop|"
    r"count_heartbeats|adaptation_note|align|mathlib|tactic|kernel|compile|leanchecker|version|guard_msgs|trans|redundant)\w*",
]
for pat in BANNED:
    m = re.search(pat, code)
    if m:
        errors.append("forbidden: %r" % m.group(0))

for m in re.finditer(r"@\[([^\]]*)\]", code):
    if m.group(1).strip() not in ("simp", "local simp"):
        errors.append("attribute @[%s] not allowed (only @[simp], @[local simp])" % m.group(1))

for m in re.finditer(r"\bset_option\b(\s+([\w.]+)\s+(\S+)(\s+in\b)?)?", code):
    name, val, has_in = m.group(2) or "", m.group(3) or "", m.group(4)
    if name not in ("maxHeartbeats", "maxRecDepth", "synthInstance.maxHeartbeats", "synthInstance.maxSize") \
            or not val.isdigit() or not has_in:
        errors.append("set_option %s %s not allowed (only numeric maxHeartbeats/maxRecDepth/synthInstance.* with `in`)"
                      % (name, val))

lines = [l for l in code.splitlines() if l.strip()]
imports = [l.strip() for l in lines if re.match(r"\s*import\b", l)]
body_started = False
for l in lines:
    if re.match(r"\s*import\b", l):
        if body_started:
            errors.append("imports must come first")
            break
    else:
        body_started = True

# ---- per mode ------------------------------------------------------------------
norm = " ".join(code.split())

if mode == "pvsnp":
    if not imports or imports[0] != FIRST_IMPORT:
        errors.append("first line must be: " + FIRST_IMPORT)
    for l in imports[1:]:
        if not re.fullmatch(r"import Mathlib(\.[A-Za-z0-9_]+)*", l):
            errors.append("only Mathlib imports may follow the first import: %r" % l)
    for want in REQUIRED_PVSNP:
        if want not in norm:
            errors.append("missing required statement: " + want)
    for name in REQUIRED_STRUCTURAL:
        if not re.search(r"\btheorem\s+" + name + r"\b", norm):
            errors.append("missing required theorem: " + name)
    if re.search(r"\btheorem\s+OMA\.disproof\b", norm) or re.search(r"\btheorem\s+OMA\.solution\b", norm):
        errors.append("the unconditional OMA.disproof/OMA.solution shape is not accepted here: state the "
                      "conditional result (P vs NP is open, so this shape would need sorry or an axiom)")
    if re.search(r"(?<![\w.])" + re.escape(TARGET) + r"(?![\w.])", norm.replace("type_of% @" + TARGET, "")):
        errors.append("the file must only mention the target through `type_of% @%s`" % TARGET)
elif mode == "core":
    if imports:
        errors.append("a core support file imports nothing (first import found: %r)" % imports[0])
else:
    errors.append("unknown mode %r (pvsnp or core)" % mode)

out["ok"] = not errors
if errors:
    out["errors"] = errors
print(json.dumps(out, ensure_ascii=False))
sys.exit(0 if not errors else 1)
