"""Export executable witnesses using the exact upstream runDual function."""


def export(witnesses):
    lines = [
        "import LangtonsAntArithRefinement",
        "",
        "namespace SixSlotSharedMarker",
        "open LangtonsAntArithRefinement",
        "",
        "def orders := [DualOrder.alssPX, .alssXP, .aslsLSAS]",
    ]
    # SLSA writes through initial x=0 before its first LOAD.
    lines += [
        "",
        "def loadAddresses (order : DualOrder) (q : Nat) (m : Nat → Nat) : List Nat :=",
        "  (List.range 15).map fun i =>",
        "    (runDual order .c .c 1 (fun p x => subMod q x p) i ⟨m,0,0⟩).p",
    ]
    for w in witnesses:
        width = w["width"]
        if w["premarked"]:
            raise ValueError("export expects an unmarked LOAD entry")
        expr = " ".join(f"if a = {a} then {x} else" for a,x in sorted(w["memory"].items()))
        trace = ", ".join(str(p) for p,_ in w["trace"])
        lines += [
            "",
            f"def memory{width} (a : Nat) : Nat := {expr} 0",
            f"theorem initial{width} (a : Nat) : memory{width} a % 8 = 0 := by",
            f"  unfold memory{width}",
            "  repeat' first | split | decide",
            f"theorem trace{width} : orders.map (fun o => loadAddresses o {1<<width} memory{width}) =",
            f"    List.replicate 3 [{trace}] := by decide",
            f"theorem covers{width} : ∀ r : Fin 8, r.val ∈ (loadAddresses .alssPX {1<<width} memory{width}).map",
            "    (· % 8) := by decide",
            f"#print axioms covers{width}",
        ]
    lines += [
        "",
        "theorem evenClosure (order : DualOrder) (q c n : Nat) (m : Nat → Nat)",
        "    (hq : 2 ∣ q) (hc : c % 2 = 0) (hm : ∀ a, m a % 2 = 0) :",
        "    (runDual order .c .c c (fun p x => subMod q x p) n ⟨m,0,0⟩).p % 2 = 0 := by",
        "  have halu (p x : Nat) (hp : p % 2 = 0) (hx : x % 2 = 0) :",
        "      subMod q x p % 2 = 0 := by",
        "    unfold subMod",
        "    rw [Nat.mod_mod_of_dvd _ hq]",
        "    have hx' := (Nat.mod_mod_of_dvd x hq).trans hx",
        "    have hp' := (Nat.mod_mod_of_dvd p hq).trans hp",
        "    by_cases hz : q = 0",
        "    · simp [hz] at *",
        "      omega",
        "    · have hlt := Nat.mod_lt p (Nat.pos_of_ne_zero hz)",
        "      obtain ⟨k, hk⟩ := hq",
        "      omega",
        "  exact (dual_pred_run order .c .c c (fun p x => subMod q x p)",
        "    (fun a => a % 2 = 0) hc halu n ⟨m,0,0⟩ hm rfl rfl).2.1",
        "",
        "#print axioms evenClosure",
        "end SixSlotSharedMarker",
        "",
    ]
    return "\n".join(lines)
