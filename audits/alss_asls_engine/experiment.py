"""Versioned, validated experiment record. Prior ledger formats remain readable."""
REQUIRED = frozenset({
    "schema_version","upstream_revision","operand_keys","machine_spec","execution_order",
    "invariant_candidates","rejected_conjectures","search_bounds","solver_status",
    "counterexample_traces","lean_theorems","axiom_dependencies","reproduction_commands",
    "final_evidence_classification",
})


REFUTED = frozenset({
    "odd_forces_realized_translation",
    "shared_reverse_three_residues",
    "independent_reverse_mixed_markers_lockout",
    "raw_last_subtract_pc_lockout",
})


def validate(record):
    if not REQUIRED <= record.keys():
        raise ValueError("missing experiment fields")
    if record["schema_version"] != 2 or len(record["upstream_revision"]) != 40:
        raise ValueError("incorrect experiment version or upstream pin")
    keys = [tuple(k) for k in record["operand_keys"]]
    if any(len(k)!=6 for k in keys) or len(keys) != 6 or len(set(keys)) != 6:
        raise ValueError("expected six distinct exact operand keys")
    rejected = REFUTED | {c["id"] for c in record["rejected_conjectures"]}
    supported = set()
    for candidate in record["invariant_candidates"]:
        if candidate["status"] == "lean_verified":
            if candidate["id"] in rejected:
                raise ValueError("a refuted invariant was promoted")
            theorem = candidate.get("lean_theorem")
            if theorem not in record["lean_theorems"] or theorem not in record["axiom_dependencies"]:
                raise ValueError("missing theorem verification")
            if not set(record["axiom_dependencies"][theorem]) <= {"propext","Quot.sound","Lean.ofReduceBool"}:
                raise ValueError("unexpected axiom dependency")
            supported.add(candidate["id"])
    verdict = record["final_evidence_classification"]
    if verdict["status"] == "excluded":
        if not record.get("native_dimacs_argument") or verdict.get("basis") not in supported:
            raise ValueError("an exclusion requires an unrestricted proof and native DIMACS argument")
        if not any(c["id"] == verdict["basis"] and c.get("scope") == "all_operands"
                   for c in record["invariant_candidates"]):
            raise ValueError("a conditional theorem cannot close an unrestricted entry")
    return record
