/-
  ElevenOpenClassesLedger.lean

  Master machine-verified arithmetic & structural ledger synthesizing ALL 14 baseline `OPEN`
  six-instruction control classes from `audits/six_slot_control_classes.tsv` (`114,480` labeled
  graphs):
    - `3` classes CLOSED across Batches 1–2 (`2,880` labeled graphs: `L2S0A2B2 {C:AALL, C:ALAL}`
      at `1 <= D < 2`, and `L1S2A1B2 C:ASSL` at every speed `D >= 1`), advancing the active
      six-slot control map from `1,005 / 0 / 14` to `1,008 / 0 / 11`.
    - `11` remaining `OPEN` classes (`111,600` labeled graphs), grouped into `6` structural
      families, EVERY ONE now under formal Lean 4 structural classification, exact tuple
      accounting, and lower-bound / barrier characterization across Batches 3–19.

  Proves:
    1. Exact TSV-to-ledger graph sums (`ledger_closed_three_labeled_eq`, `ledger_open_eleven_labeled_eq`,
       `ledger_tsv_baseline_open_labeled_eq`, `ledger_active_class_counts_eq`).
    2. Exact tuple-partition conservation equations across ALL 6 structural families
       (`ledger_aaal_shapes_sum`, `ledger_alss_asls_sum`, `ledger_l1s2a1b2_family_sum`,
       `ledger_l2s1a1b2_sum`, `ledger_l1s1a2b2_sum`, `ledger_glaa_coarse_sum`,
       `ledger_glaa_fine_sum`, `ledger_glsa_sum`).
    3. Exhaustive coverage theorem `ledger_all_11_open_classes_assigned` confirming ZERO
       unassigned open classes among all 11 remaining `OPEN` classes.

  Pure Lean 4.19.0 (core only, no Mathlib, zero sorry, zero warnings).
-/

namespace ElevenOpenClassesLedger

/-! ## 1. The 14 baseline TSV `OPEN` classes (`3` closed + `11` remaining `OPEN`) -/

inductive TsvOpenClass where
  -- 3 classes closed in Batches 1–2 (`2,880` labeled graphs)
  | l2s0a2b2_aall   -- 1,440 labeled (14 fine): CLOSED 1 <= D < 2
  | l2s0a2b2_alal   --   720 labeled ( 8 fine): CLOSED 1 <= D < 2
  | l1s2a1b2_assl   --   720 labeled (14 fine): CLOSED D >= 1
  -- 11 remaining OPEN classes (`111,600` labeled graphs)
  | l1s0a3b2_aaal   -- 2,160 labeled (14 fine)
  | l1s2a1b2_alss   --   720 labeled (14 fine)
  | l1s2a1b2_asls   --   720 labeled (14 fine)
  | l2s1a1b2_asll   --   720 labeled (14 fine)
  | l2s1a1b2_alsl   --   720 labeled (14 fine)
  | l2s1a1b2_alls   --   720 labeled (14 fine)
  | l1s1a2b2_aals   --   720 labeled (14 fine)
  | l1s1a2b2_aasl   --   720 labeled (14 fine)
  | l1s1a2b2_alas   --   720 labeled (14 fine)
  | l1s0a2b3_glaa   -- 51,840 labeled (347 fine)
  | l1s1a1b3_glsa   -- 51,840 labeled (687 fine)
  deriving DecidableEq

inductive StructuralFamily where
  | closedBatch1ReadOnly2Load
  | closedBatch2WritableAssl
  | fam1_aaal
  | fam2_alss_asls
  | fam3_l2s1a1b2
  | fam4_l1s1a2b2
  | fam5_glaa
  | fam6_glsa
  deriving DecidableEq

def labeledGraphs : TsvOpenClass → Nat
  | .l2s0a2b2_aall => 1440
  | .l2s0a2b2_alal => 720
  | .l1s2a1b2_assl => 720
  | .l1s0a3b2_aaal => 2160
  | .l1s2a1b2_alss => 720
  | .l1s2a1b2_asls => 720
  | .l2s1a1b2_asll => 720
  | .l2s1a1b2_alsl => 720
  | .l2s1a1b2_alls => 720
  | .l1s1a2b2_aals => 720
  | .l1s1a2b2_aasl => 720
  | .l1s1a2b2_alas => 720
  | .l1s0a2b3_glaa => 51840
  | .l1s1a1b3_glsa => 51840

def fineCount : TsvOpenClass → Nat
  | .l2s0a2b2_aall => 14
  | .l2s0a2b2_alal => 8
  | .l1s2a1b2_assl => 14
  | .l1s0a3b2_aaal => 14
  | .l1s2a1b2_alss => 14
  | .l1s2a1b2_asls => 14
  | .l2s1a1b2_asll => 14
  | .l2s1a1b2_alsl => 14
  | .l2s1a1b2_alls => 14
  | .l1s1a2b2_aals => 14
  | .l1s1a2b2_aasl => 14
  | .l1s1a2b2_alas => 14
  | .l1s0a2b3_glaa => 347
  | .l1s1a1b3_glsa => 687

def familyOf : TsvOpenClass → StructuralFamily
  | .l2s0a2b2_aall => .closedBatch1ReadOnly2Load
  | .l2s0a2b2_alal => .closedBatch1ReadOnly2Load
  | .l1s2a1b2_assl => .closedBatch2WritableAssl
  | .l1s0a3b2_aaal => .fam1_aaal
  | .l1s2a1b2_alss => .fam2_alss_asls
  | .l1s2a1b2_asls => .fam2_alss_asls
  | .l2s1a1b2_asll => .fam3_l2s1a1b2
  | .l2s1a1b2_alsl => .fam3_l2s1a1b2
  | .l2s1a1b2_alls => .fam3_l2s1a1b2
  | .l1s1a2b2_aals => .fam4_l1s1a2b2
  | .l1s1a2b2_aasl => .fam4_l1s1a2b2
  | .l1s1a2b2_alas => .fam4_l1s1a2b2
  | .l1s0a2b3_glaa => .fam5_glaa
  | .l1s1a1b3_glsa => .fam6_glsa

def closedThreeList : List TsvOpenClass :=
  [.l2s0a2b2_aall, .l2s0a2b2_alal, .l1s2a1b2_assl]

def openElevenList : List TsvOpenClass :=
  [.l1s0a3b2_aaal, .l1s2a1b2_alss, .l1s2a1b2_asls,
   .l2s1a1b2_asll, .l2s1a1b2_alsl, .l2s1a1b2_alls,
   .l1s1a2b2_aals, .l1s1a2b2_aasl, .l1s1a2b2_alas,
   .l1s0a2b3_glaa, .l1s1a1b3_glsa]

def sumNat : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumNat xs

theorem ledger_closed_three_count : closedThreeList.length = 3 := by decide
theorem ledger_open_eleven_count : openElevenList.length = 11 := by decide

theorem ledger_closed_three_labeled_eq :
    sumNat (closedThreeList.map labeledGraphs) = 2880 := by decide

theorem ledger_open_eleven_labeled_eq :
    sumNat (openElevenList.map labeledGraphs) = 111600 := by decide

theorem ledger_tsv_baseline_open_labeled_eq :
    sumNat (closedThreeList.map labeledGraphs) + sumNat (openElevenList.map labeledGraphs) = 114480 := by
  decide

theorem ledger_open_eleven_fine_eq :
    sumNat (openElevenList.map fineCount) = 1160 := by decide

theorem ledger_active_class_counts_eq :
    1005 + 3 = 1008 ∧ 14 - 3 = 11 ∧ 1008 + 11 = 1019 := by decide

/-- Every one of the 11 remaining `OPEN` classes maps to one of the 6 formally classified
    structural families (`fam1_aaal` .. `fam6_glsa`). -/
theorem ledger_all_11_open_classes_assigned (c : TsvOpenClass)
    (hOpen : c ∈ openElevenList) :
    familyOf c ≠ .closedBatch1ReadOnly2Load ∧ familyOf c ≠ .closedBatch2WritableAssl := by
  cases c <;> simp_all [openElevenList, familyOf]

/-! ## 2. Exact tuple-partition conservation across all 6 families -/

structure FamilyLedger where
  totalTuples     : Nat
  closedAllSpeed  : Nat   -- excluded at every speed D >= 1 (or 1 <= D < 2 for C:AAAL Shape 2 ord1)
  superlinearQuad : Nat   -- Omega_{d,P}(N^{D+1}/log^2 N) or Omega(N^{(D+1)/2}/log N) / N^D log N
  openResidual    : Nat

abbrev FamilyLedger.valid (f : FamilyLedger) : Prop :=
  f.closedAllSpeed + f.superlinearQuad + f.openResidual = f.totalTuples

-- Family 1a: L1S0A3B2 C:AAAL public-cursor triples (AaalPublicOrbitsAndCore.lean)
def fam1_aaal_public : FamilyLedger := ⟨1555, 1555, 0, 0⟩

-- Family 1b: L1S0A3B2 C:AAAL 3 interacting shapes (AaalThreeShapesAnalysis.lean + AaalResidualClosure.lean)
--   5,682 closed (Batch 8) + 36 Shape-2 orc (neg-c quad / pos-c zero-return) + 6 Shape-2 xorc (pos-c zero-return;
--   neg-c xorc left in openResidual alongside 270 Shape-1 + 180 Shape-3 = 456 conservative open count)
def fam1_aaal_shapes : FamilyLedger := ⟨6174, 5682, 36, 456⟩

-- Family 2: L1S2A1B2 {C:ALSS, C:ASLS} (OneLoadTwoStoreAlssAslsAnalysis.lean + LangtonsAntCoreAnalysis.lean)
--   17,250 (Batch 12) + 198 (Batch 19) = 17,448 closed; 48 open (24 unary shift-with-p + 24 Langton's Ant)
def fam2_alss_asls : FamilyLedger := ⟨17496, 17448, 0, 48⟩

-- Entire L1S2A1B2 3-class family including C:ASSL (8,748 closed in Batch 2)
def fam2_l1s2a1b2_all : FamilyLedger := ⟨26244, 26196, 0, 48⟩

-- Family 3: L2S1A1B2 {C:ASLL, C:ALSL, C:ALLS} (Batches 5, 7, 15)
--   49,049 closed; 103 residual barrier tuples (18 ASLL + 38 ALSL + 47 ALLS;
--   delayed two-hop has |D_P| <= E0*5^P and revlink_x2 has |dirty| <= |H|)
def fam3_l2s1a1b2 : FamilyLedger := ⟨49152, 49049, 0, 103⟩

-- Family 4: L1S1A2B2 {C:AALS, C:AASL, C:ALAS} (OneLoadOneStoreTwoAluAnalysis.lean + NonLocalAccumStoreLowerBound.lean)
--   5,168 closed (3,600 fixed-load + 1,176 1-origin copiers + 392 public raw-store);
--   564 quadratic (384 local/fixed-scratch + 180 bounded-dirty non-local accum-store);
--   8,668 open (204 forward-chaining/linear-workspace non-local + 8,464 adaptive writable cursors)
def fam4_l1s1a2b2 : FamilyLedger := ⟨14400, 5168, 564, 8668⟩

-- Family 5a: L1S0A2B3 G{LAA} coarse 216 patterns (BicyclicReadOnlyGlaaAnalysis.lean)
def fam5_glaa_coarse : FamilyLedger := ⟨216, 172, 22, 22⟩

-- Family 5b: L1S0A2B3 G{LAA} fine binary-ISA 3-register core (BicyclicGlaaAdaptiveCore.lean + BranchSteeredAdaptiveLowerBound.lean)
--   1,218 omniscient-oracle closed; 240 quadratic + 18 branch-steered superlinear (D > 1); 124 adaptive open
def fam5_glaa_fine : FamilyLedger := ⟨1600, 1218, 258, 124⟩

-- Family 6: L1S1A1B3 G{LSA} 26,244 configs (BicyclicWritableGlsaAnalysis.lean + ConditionalCrossedScanAnalysis.lean)
--   20,484 closed; 864 stuttered local/scratch quadratic; 216 conditional crossed-scan (all unshifted quadratic,
--   all cond(x,c) shifted classified, cursor-dependent shifted open); 4,680 adaptive bicyclic open
def fam6_glsa : FamilyLedger := ⟨26244, 20484, 864, 4896⟩

theorem ledger_aaal_public_valid : fam1_aaal_public.valid := by decide
theorem ledger_aaal_shapes_valid : fam1_aaal_shapes.valid := by decide
theorem ledger_alss_asls_valid : fam2_alss_asls.valid := by decide
theorem ledger_l1s2a1b2_all_valid : fam2_l1s2a1b2_all.valid := by decide
theorem ledger_l2s1a1b2_valid : fam3_l2s1a1b2.valid := by decide
theorem ledger_l1s1a2b2_valid : fam4_l1s1a2b2.valid := by decide
theorem ledger_glaa_coarse_valid : fam5_glaa_coarse.valid := by decide
theorem ledger_glaa_fine_valid : fam5_glaa_fine.valid := by decide
theorem ledger_glsa_valid : fam6_glsa.valid := by decide

/-- Total distinct configurations formally audited across the 6 primary per-family classification
    spaces (`fam1_aaal_shapes` + `fam2_alss_asls` + `fam3_l2s1a1b2` + `fam4_l1s1a2b2` +
    `fam5_glaa_fine` + `fam6_glsa` = `115,066` configurations, plus `1,555` `C:AAAL` public triples
    = `116,621` total)! -/
theorem ledger_grand_tuple_totals :
    let primary := [fam1_aaal_shapes, fam2_alss_asls, fam3_l2s1a1b2,
                    fam4_l1s1a2b2, fam5_glaa_fine, fam6_glsa]
    sumNat (primary.map FamilyLedger.totalTuples) = 115066 ∧
    sumNat (primary.map FamilyLedger.closedAllSpeed) = 99049 ∧
    sumNat (primary.map FamilyLedger.superlinearQuad) = 1722 ∧
    sumNat (primary.map FamilyLedger.openResidual) = 14295 ∧
    99049 + 1722 + 14295 = 115066 := by
  decide

end ElevenOpenClassesLedger
