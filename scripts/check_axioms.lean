module

public import Lean
public import PersuasiveCal

/-!
Fail-closed `.olean` isolation, axiom/computability, extended compiler-override
and meta/IO/partial source guard, and specification-lock audit for `PersuasiveCal`
(Lean 4.36.0 + Mathlib4 v4.36.0).

0. **Tier 0 — `PersuasiveCal.Statement` `.olean` isolation check:**
   imports `PersuasiveCal.Statement` independently via `Lean.importModules`
   (`trustLevel := 0, loadExts := false`) and asserts:
   (a) every direct import begins with `Init`, `Std`, or `Mathlib`, and the transitive
       `header.moduleNames` contains zero other `PersuasiveCal.*` modules;
   (b) zero non-internal user `ConstantInfo.thmInfo` and zero `ConstantInfo.axiomInfo`
       among `PersuasiveCal.Statement`'s own `modData.constNames` (filtering Lean 4
       compiler-auxiliary lemmas via `isCompilerAuxName`).
1. **Compile-time specification locks (`StatementLocks`):** confirm definitional equality
   between the proved master & headline specification theorems in `PersuasiveCal/Master.lean`
   and all six top-level `: Prop` specifications in `PersuasiveCal/Statement.lean`.
2. **Tier 1a — Computable real/`Finset`/calibration/LP/specification definitions
   (`!isNoncomputable && !isUnsafe`, standard `{propext, Classical.choice, Quot.sound}`):**
   covers all `33` exported computable definitions in `PersuasiveCal/Statement.lean`
   (note: Tier 1b choice-free `[propext, Quot.sound]` count is `0` because all domain
   objects use `ℝ` or `open scoped Classical`; all `31` `noncomputable def`s are also
   checked safe and strictly inside standard three axioms).
3. **Tier 2 — Principal theorems (`!isUnsafe`, `{propext, Classical.choice, Quot.sound}`):**
   `77` headline and principal theorems spanning all `7` proof modules (`Foundation`,
   `HingeIntegral`, `ShiftExplosion`, `MultiReceiverDecCal`, `SkepticalBlackout`,
   `SCDLLPDuality`, and `Master`).
4. **Tier 3 — Fail-closed compiler-override, `unsafe`, and extended meta/IO/partial source guard:**
   scans `PersuasiveCal.lean`, all `8` `.lean` files in `PersuasiveCal/`, and
   `scripts/specification_checks.lean` (`10` non-exempt files total) after stripping nested
   block/line comments, string literals, raw strings, and char literals (keeping `«...»`
   guillemets atomic), failing closed if any `unsafe`, `implemented_by`, `csimp`, attribute
   `implemented_by`/`extern`/`csimp`, or extended forbidden token (`partial`, `initialize`,
   `builtin_initialize`, `run_cmd`, `IO.`, `Lean.Elab`, `opaque`, `macro`, `macro_rules`,
   `syntax`) appears.
-/

section StatementLocks

example : PersuasiveCal.FoundationSpec_Prop :=
  PersuasiveCal.foundationSpec

example : PersuasiveCal.MainTheorem1_Prop :=
  PersuasiveCal.mainTheorem1

example : PersuasiveCal.MainTheorem2_Prop :=
  PersuasiveCal.mainTheorem2

example : PersuasiveCal.MainTheorem3_Prop :=
  PersuasiveCal.mainTheorem3

example : PersuasiveCal.MainTheorem4_Prop :=
  PersuasiveCal.mainTheorem4

example : PersuasiveCal.NVSuite_Prop :=
  PersuasiveCal.nvSuite

example :
    PersuasiveCal.FoundationSpec_Prop ∧
    PersuasiveCal.MainTheorem1_Prop ∧
    PersuasiveCal.MainTheorem2_Prop ∧
    PersuasiveCal.MainTheorem3_Prop ∧
    PersuasiveCal.MainTheorem4_Prop ∧
    PersuasiveCal.NVSuite_Prop :=
  PersuasiveCal.persuasiveCalMaster

end StatementLocks

namespace AuditHelpers

meta section

def isIdentChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '\''

/-- Compiler-auxiliary name classifier (recursive component & `.isInternalDetail` check). -/
def hasInternalComponent : Lean.Name → Bool
  | .anonymous => false
  | .num _ _ => true
  | n@(.str p _) => n.isInternalDetail || hasInternalComponent p

def isCompilerAuxName (declName : Lean.Name) : Bool :=
  if Lean.isPrivateName declName then
    match Lean.privateToUserName? declName with
    | some u => hasInternalComponent u
    | none => true
  else
    hasInternalComponent declName

def isAllowedStmtImport (m : Lean.Name) : Bool :=
  let s := m.toString
  s == "Init" || s.startsWith "Init." ||
  s == "Std" || s.startsWith "Std." ||
  s == "Mathlib" || s.startsWith "Mathlib."

def isOwnPkgModule (m : Lean.Name) : Bool :=
  let s := m.toString
  s == "PersuasiveCal" || s.startsWith "PersuasiveCal."

/-- Strip Lean line comments (`--`), nested block comments (`/- ... -/`), raw strings
    (`r#*"..."#*`), string literals (`"..."`), and char literals, keeping guillemet
    identifiers (`«...»`) atomic and preserving token boundaries with spaces. -/
def stripLeanCommentsAndStrings (src : String) : String := Id.run do
  let cs := src.toList.toArray
  let n := cs.size
  let mut out : Array Char := Array.mkEmpty n
  let mut i : Nat := 0
  let mut blockDepth : Nat := 0
  let mut inLine : Bool := false
  while i < n do
    let c := cs[i]!
    let next? : Option Char := if i + 1 < n then some cs[i + 1]! else none
    if inLine then
      if c == '\n' then
        inLine := false
        out := out.push '\n'
      else
        out := out.push ' '
      i := i + 1
    else if blockDepth > 0 then
      if c == '/' && next? == some '-' then
        blockDepth := blockDepth + 1
        out := out.push ' '; out := out.push ' '
        i := i + 2
      else if c == '-' && next? == some '/' then
        blockDepth := blockDepth - 1
        out := out.push ' '; out := out.push ' '
        i := i + 2
      else
        out := out.push (if c == '\n' then '\n' else ' ')
        i := i + 1
    else if c == '-' && next? == some '-' then
      inLine := true
      out := out.push ' '; out := out.push ' '
      i := i + 2
    else if c == '/' && next? == some '-' then
      blockDepth := 1
      out := out.push ' '; out := out.push ' '
      i := i + 2
    else if c == '«' then
      out := out.push c
      i := i + 1
      while i < n && cs[i]! != '»' do
        out := out.push cs[i]!
        i := i + 1
      if i < n then
        out := out.push '»'
        i := i + 1
    else if c == 'r' && (i == 0 || !isIdentChar cs[i - 1]!) then
      let mut j := i + 1
      while j < n && cs[j]! == '#' do
        j := j + 1
      if j < n && cs[j]! == '"' then
        let hashes := j - (i + 1)
        let mut k := j + 1
        let mut done := false
        while k < n && !done do
          if cs[k]! == '"' && k + hashes < n then
            let mut ok := true
            for h in [1:hashes + 1] do
              if cs[k + h]! != '#' then ok := false
            if ok then
              k := k + hashes + 1
              done := true
            else
              k := k + 1
          else
            k := k + 1
        for p in [i:k] do
          out := out.push (if cs[p]! == '\n' then '\n' else ' ')
        i := k
      else
        out := out.push c
        i := i + 1
    else if c == '"' then
      out := out.push ' '
      i := i + 1
      let mut closed := false
      while i < n && !closed do
        let ch := cs[i]!
        if ch == '\\' && i + 1 < n then
          out := out.push ' '; out := out.push ' '
          i := i + 2
        else if ch == '"' then
          out := out.push ' '
          i := i + 1
          closed := true
        else
          out := out.push (if ch == '\n' then '\n' else ' ')
          i := i + 1
    else if c == '\'' && (i == 0 || !isIdentChar cs[i - 1]!) &&
        i + 3 < n && cs[i + 1]! == '\\' && cs[i + 3]! == '\'' then
      out := out.push ' '; out := out.push ' '; out := out.push ' '; out := out.push ' '
      i := i + 4
    else if c == '\'' && (i == 0 || !isIdentChar cs[i - 1]!) &&
        i + 2 < n && cs[i + 1]! != '\'' && cs[i + 2]! == '\'' then
      out := out.push ' '; out := out.push ' '; out := out.push ' '
      i := i + 3
    else
      out := out.push c
      i := i + 1
  return String.ofList out.toList

def extractIdentTokens (s : String) : Array String := Id.run do
  let cs := s.toList.toArray
  let n := cs.size
  let mut toks : Array String := #[]
  let mut i : Nat := 0
  while i < n do
    if cs[i]! == '«' then
      let mut j := i + 1
      let mut buf : Array Char := #[]
      while j < n && cs[j]! != '»' do
        buf := buf.push cs[j]!
        j := j + 1
      toks := toks.push (String.ofList buf.toList)
      i := if j < n then j + 1 else j
    else if isIdentChar cs[i]! then
      let mut j := i
      let mut buf : Array Char := #[]
      while j < n && isIdentChar cs[j]! do
        buf := buf.push cs[j]!
        j := j + 1
      toks := toks.push (String.ofList buf.toList)
      i := j
    else
      i := i + 1
  return toks

def containsDottedPrefix (s : String) (lhs : String) (rhs? : Option String := none) : Bool := Id.run do
  let cs := s.toList.toArray
  let n := cs.size
  let mut i : Nat := 0
  while i < n do
    if isIdentChar cs[i]! then
      let mut j := i
      let mut buf : Array Char := #[]
      while j < n && isIdentChar cs[j]! do
        buf := buf.push cs[j]!
        j := j + 1
      let tok := String.ofList buf.toList
      if tok == lhs && j < n && cs[j]! == '.' then
        match rhs? with
        | none => return true
        | some want =>
          let mut k := j + 1
          let mut buf2 : Array Char := #[]
          while k < n && isIdentChar cs[k]! do
            buf2 := buf2.push cs[k]!
            k := k + 1
          if String.ofList buf2.toList == want then
            return true
      i := j
    else
      i := i + 1
  return false

def extractAttrBlocks (s : String) : Array String := Id.run do
  let cs := s.toList.toArray
  let n := cs.size
  let kw := "attribute".toList.toArray
  let mut blocks : Array String := #[]
  let mut i : Nat := 0
  while i < n do
    let isAtBracket := cs[i]! == '@' && i + 1 < n && cs[i + 1]! == '['
    let prevNonIdent := i == 0 || !isIdentChar cs[i - 1]!
    let mut isAttrKw := false
    if prevNonIdent && i + kw.size < n then
      isAttrKw := true
      for k in [0:kw.size] do
        if cs[i + k]! != kw[k]! then
          isAttrKw := false
      if isAttrKw && isIdentChar cs[i + kw.size]! then
        isAttrKw := false
    if isAtBracket then
      let mut j := i + 2
      let mut depth : Nat := 1
      let mut buf : Array Char := #[]
      while j < n && depth > 0 do
        let ch := cs[j]!
        if ch == '[' then depth := depth + 1
        else if ch == ']' then depth := depth - 1
        if depth > 0 then buf := buf.push ch
        j := j + 1
      blocks := blocks.push (String.ofList buf.toList)
      i := j
    else if isAttrKw then
      let mut j := i + kw.size
      while j < n && cs[j]!.isWhitespace do
        j := j + 1
      if j < n && cs[j]! == '[' then
        j := j + 1
        let mut depth : Nat := 1
        let mut buf : Array Char := #[]
        while j < n && depth > 0 do
          let ch := cs[j]!
          if ch == '[' then depth := depth + 1
          else if ch == ']' then depth := depth - 1
          if depth > 0 then buf := buf.push ch
          j := j + 1
        blocks := blocks.push (String.ofList buf.toList)
        i := j
      else
        i := i + kw.size
    else
      i := i + 1
  return blocks

def resolveByUserName (env : Lean.Environment) (target : Lean.Name) :
    Except String (Lean.Name × Lean.ConstantInfo) :=
  match env.find? target with
  | some info => .ok (target, info)
  | none =>
    let hits := env.constants.fold (init := #[]) fun acc nm info =>
      if Lean.privateToUserName? nm == some target then acc.push (nm, info) else acc
    if hits.size == 1 then .ok hits[0]!
    else if hits.isEmpty then .error s!"missing declaration: {target}"
    else .error s!"ambiguous private declaration {target}: {hits.map (·.1)}"

end

end AuditHelpers

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut violations : Array String := #[]

  -- Tier 0: Statement.lean .olean isolation check (trustLevel := 0, loadExts := false)
  IO.println "=== Tier 0: PersuasiveCal.Statement .olean Isolation Check ==="
  let stmtMod : Name := `PersuasiveCal.Statement
  Lean.initSearchPath (← Lean.findSysroot)
  let stmtEnv ← Lean.importModules #[{ module := stmtMod }] {} (trustLevel := 0) (loadExts := false)
  let mut stmtDirectCount : Nat := 0
  let mut stmtTransCount : Nat := 0
  let mut stmtUserThmCount : Nat := 0
  let mut stmtIntThmCount : Nat := 0
  let mut stmtNonIntCount : Nat := 0
  let mut stmtTotalCount : Nat := 0
  match stmtEnv.getModuleIdx? stmtMod with
  | none => violations := violations.push s!"[Tier 0] module {stmtMod} missing after importModules"
  | some mIdx =>
    let modData := stmtEnv.header.moduleData[mIdx.toNat]!
    stmtDirectCount := modData.imports.size
    for imp in modData.imports do
      if !AuditHelpers.isAllowedStmtImport imp.module then
        violations := violations.push s!"[Tier 0] disallowed direct import in {stmtMod}: {imp.module}"
    for m in stmtEnv.header.moduleNames do
      if m != stmtMod then
        stmtTransCount := stmtTransCount + 1
        if AuditHelpers.isOwnPkgModule m then
          violations := violations.push s!"[Tier 0] transitive own-package import in {stmtMod}: {m}"
    let privStmtEnv := stmtEnv.setExporting false
    for cName in modData.constNames do
      let some cInfo := privStmtEnv.find? cName | continue
      stmtTotalCount := stmtTotalCount + 1
      let isAux := AuditHelpers.isCompilerAuxName cName
      if !isAux then stmtNonIntCount := stmtNonIntCount + 1
      match cInfo with
      | .thmInfo _ =>
        if isAux then stmtIntThmCount := stmtIntThmCount + 1
        else
          stmtUserThmCount := stmtUserThmCount + 1
          violations := violations.push s!"[Tier 0] non-internal theorem in {stmtMod}: {cName}"
      | .axiomInfo _ =>
        violations := violations.push s!"[Tier 0] custom axiom in {stmtMod}: {cName}"
      | _ => pure ()
    if stmtUserThmCount == 0 then
      IO.println s!"  [OK-T0] {stmtMod}: directImports={stmtDirectCount} (all Init/Std/Mathlib), transitiveOtherMods={stmtTransCount} (0 own-pkg), userThms=0, internalAuxThms={stmtIntThmCount}, nonIntDecls={stmtNonIntCount}, totalDecls={stmtTotalCount}"

  -- Tier 1a: Computable real/Finset/calibration/LP/spec defs (standard 3 axioms, !isNoncomputable && !isUnsafe)
  let allowedStd : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let tier1aTargets : List Name := [
    `PersuasiveCal.CalDist.Valid,
    `PersuasiveCal.outcomeMean,
    `PersuasiveCal.predMean,
    `PersuasiveCal.manipGain,
    `PersuasiveCal.ece1,
    `PersuasiveCal.ece2Sq,
    `PersuasiveCal.expUtil,
    `PersuasiveCal.IsBoundedTask,
    `PersuasiveCal.IsBestResp,
    `PersuasiveCal.taskSwapRegret,
    `PersuasiveCal.HasDecCEBound,
    `PersuasiveCal.softWeight,
    `PersuasiveCal.binMass,
    `PersuasiveCal.binOutcomeMass,
    `PersuasiveCal.IsCalCoupling,
    `PersuasiveCal.dStar,
    `PersuasiveCal.HasConvexFibers,
    `PersuasiveCal.CorrPred2D.ValidClosed,
    `PersuasiveCal.CorrPred2D.ValidStrict,
    `PersuasiveCal.CorrPred2D.IsDecCalZero,
    `PersuasiveCal.CorrPred2D.mass01,
    `PersuasiveCal.IsSkepticalActive,
    `PersuasiveCal.LPSCDLFeasible,
    `PersuasiveCal.lpSCDLObj,
    `PersuasiveCal.LPSCDLDualFeasible,
    `PersuasiveCal.lpSCDLDualObj,
    `PersuasiveCal.subsetSumTheta,
    `PersuasiveCal.FoundationSpec_Prop,
    `PersuasiveCal.MainTheorem1_Prop,
    `PersuasiveCal.MainTheorem2_Prop,
    `PersuasiveCal.MainTheorem3_Prop,
    `PersuasiveCal.MainTheorem4_Prop,
    `PersuasiveCal.NVSuite_Prop
  ]
  IO.println "=== Tier 1a: Computable Real/Finset/Calibration/LP/Spec Defs (standard 3 axioms, computable=true, unsafe=false) ==="
  for userNm in tier1aTargets do
    match AuditHelpers.resolveByUserName env userNm with
    | .error msg => violations := violations.push s!"[Tier 1a] {msg}"
    | .ok (declName, info) =>
      let isNoncomp := Lean.isNoncomputable env declName
      let isUns := info.isUnsafe
      let axioms ← liftCoreM (Lean.collectAxioms declName)
      let disallowed := axioms.filter fun ax => !allowedStd.contains ax
      if isNoncomp then violations := violations.push s!"[Tier 1a] {userNm} is noncomputable"
      if isUns then violations := violations.push s!"[Tier 1a] {userNm} is unsafe"
      if !disallowed.isEmpty then
        violations := violations.push s!"[Tier 1a] {userNm} disallowed axioms: {disallowed.toList}"
      if !isNoncomp && !isUns && disallowed.isEmpty then
        IO.println s!"  [OK-T1a] {userNm} : {axioms.toList} (computable=true, unsafe=false)"

  -- Tier 1b: Noncomputable real/supremum/division specification defs (standard 3 axioms, unsafe=false)
  let tier1bNoncompTargets : List Name := [
    `PersuasiveCal.calMass,
    `PersuasiveCal.vcdlAtLeft,
    `PersuasiveCal.vcdlAtRight,
    `PersuasiveCal.vcdl,
    `PersuasiveCal.cdl,
    `PersuasiveCal.softBinnedDist,
    `PersuasiveCal.binECE1,
    `PersuasiveCal.binCalMass,
    `PersuasiveCal.scfdl,
    `PersuasiveCal.scdl_m,
    `PersuasiveCal.scdl,
    `PersuasiveCal.phiM,
    `PersuasiveCal.phiWeighted,
    `PersuasiveCal.distCal,
    `PersuasiveCal.gridQuadUtil,
    `PersuasiveCal.shiftDist,
    `PersuasiveCal.decLadderDist,
    `PersuasiveCal.clusteredSlope,
    `PersuasiveCal.clusteredIntercept,
    `PersuasiveCal.clusteredUtil,
    `PersuasiveCal.clusteredDist,
    `PersuasiveCal.skepticalActMass,
    `PersuasiveCal.skepticalRelWelfare,
    `PersuasiveCal.revBefore,
    `PersuasiveCal.revAfter,
    `PersuasiveCal.detDist,
    `PersuasiveCal.detActMass,
    `PersuasiveCal.binThreshBR,
    `PersuasiveCal.gridChannelDist,
    `PersuasiveCal.subsetSumLam,
    `PersuasiveCal.partLam
  ]
  IO.println "=== Tier 1b: Noncomputable Real/Supremum/Division Spec Defs (standard 3 axioms, unsafe=false; 0 choice-free defs) ==="
  for userNm in tier1bNoncompTargets do
    match AuditHelpers.resolveByUserName env userNm with
    | .error msg => violations := violations.push s!"[Tier 1b] {msg}"
    | .ok (declName, info) =>
      let isUns := info.isUnsafe
      let axioms ← liftCoreM (Lean.collectAxioms declName)
      let disallowed := axioms.filter fun ax => !allowedStd.contains ax
      if isUns then violations := violations.push s!"[Tier 1b] {userNm} is unsafe"
      if !disallowed.isEmpty then
        violations := violations.push s!"[Tier 1b] {userNm} disallowed axioms: {disallowed.toList}"
      if !isUns && disallowed.isEmpty then
        IO.println s!"  [OK-T1b] {userNm} : {axioms.toList} (unsafe=false)"

  -- Tier 2: Headline & principal theorems across all 7 proof modules
  let tier2Targets : List Name := [
    -- Master (8)
    `PersuasiveCal.foundationSpec,
    `PersuasiveCal.mainTheorem1,
    `PersuasiveCal.mainTheorem2,
    `PersuasiveCal.mainTheorem3,
    `PersuasiveCal.mainTheorem4,
    `PersuasiveCal.nvSuite,
    `PersuasiveCal.persuasiveCalMaster,
    `PersuasiveCal.persuasiveCal_universal_summary,
    -- Foundation (12)
    `PersuasiveCal.weighted_cauchy_schwarz,
    `PersuasiveCal.ece1_sq_le_ece2Sq,
    `PersuasiveCal.vcdl_grid_integral_eq_half_ece2Sq,
    `PersuasiveCal.foundation_f1,
    `PersuasiveCal.foundation_f4,
    `PersuasiveCal.foundation_f5,
    `PersuasiveCal.cdl_le_two_ece1,
    `PersuasiveCal.ece2Sq_le_cdl,
    `PersuasiveCal.vcdl_le_cdl,
    `PersuasiveCal.two_vcdl_half_le_cdl,
    `PersuasiveCal.cdl_le_two_vcdl,
    `PersuasiveCal.foundation_f2,
    -- HingeIntegral (14)
    `PersuasiveCal.softWeight_moments,
    `PersuasiveCal.scfdl_top_eq_zero,
    `PersuasiveCal.scdl_m_le_double,
    `PersuasiveCal.scdl_m_le_vcdl,
    `PersuasiveCal.scdl_le_cdl,
    `PersuasiveCal.foundation_f3,
    `PersuasiveCal.foundationSpec_holds,
    `PersuasiveCal.scfdl_sum_eq_phiWeighted,
    `PersuasiveCal.phiM_quadratic_sandwich,
    `PersuasiveCal.binECE1_calMass_scdl_m_bound,
    `PersuasiveCal.distCal_le_half_inv_add_binECE1,
    `PersuasiveCal.distCal_scdl_sharpening,
    `PersuasiveCal.mainTheorem1a_holds,
    `PersuasiveCal.mainTheorem1c_holds,
    -- ShiftExplosion (10)
    `PersuasiveCal.softBinnedDist_idempotent,
    `PersuasiveCal.shiftDist_vcdl_eq_low,
    `PersuasiveCal.shiftDist_vcdl_eq_high,
    `PersuasiveCal.shiftDist_scdl_m_exact,
    `PersuasiveCal.mainTheorem1b_i_holds,
    `PersuasiveCal.gridQuadUtil_spec,
    `PersuasiveCal.manipGain_universal_bounds,
    `PersuasiveCal.dStar_spec,
    `PersuasiveCal.mainTheorem1b_ii_holds,
    `PersuasiveCal.nv1_holds,
    -- MultiReceiverDecCal (11)
    `PersuasiveCal.decLadderDist_core,
    `PersuasiveCal.mainTheorem2a_i_holds,
    `PersuasiveCal.mainTheorem2a_ii_holds,
    `PersuasiveCal.mainTheorem2b_i_holds,
    `PersuasiveCal.corrPred2D_perfect_cal_zero,
    `PersuasiveCal.corrPred2D_dual_bounds,
    `PersuasiveCal.corrPred2D_closed_primal,
    `PersuasiveCal.corrPred2D_strict_interior,
    `PersuasiveCal.mainTheorem2b_ii_holds,
    `PersuasiveCal.mainTheorem2_holds,
    `PersuasiveCal.nv2_holds,
    -- SkepticalBlackout (7)
    `PersuasiveCal.vcdl_le_ece1,
    `PersuasiveCal.skeptical_master_bounds,
    `PersuasiveCal.mainTheorem3c_holds,
    `PersuasiveCal.skeptical_strategic_upper,
    `PersuasiveCal.skeptical_strategic_witness,
    `PersuasiveCal.mainTheorem3_holds,
    `PersuasiveCal.nv3_holds,
    -- SCDLLPDuality (15)
    `PersuasiveCal.scdl_m_two_le_half,
    `PersuasiveCal.mainTheorem4a_holds,
    `PersuasiveCal.revBefore_after_basic,
    `PersuasiveCal.mainTheorem4b_holds,
    `PersuasiveCal.algebraic_farkas_strong,
    `PersuasiveCal.std_lp_strong_duality,
    `PersuasiveCal.gridChannelDist_equiv,
    `PersuasiveCal.mainTheorem4c_holds,
    `PersuasiveCal.detDist_valid_and_fiber,
    `PersuasiveCal.mainTheorem4d_i_holds,
    `PersuasiveCal.mainTheorem4d_ii_holds,
    `PersuasiveCal.mainTheorem4d_iii_holds,
    `PersuasiveCal.mainTheorem4_holds,
    `PersuasiveCal.nv4_holds,
    `PersuasiveCal.nv5_holds
  ]
  IO.println "=== Tier 2: Principal Theorems Across All 7 Proof Modules (standard 3 axioms, safe) ==="
  for userNm in tier2Targets do
    match AuditHelpers.resolveByUserName env userNm with
    | .error msg => violations := violations.push s!"[Tier 2] {msg}"
    | .ok (declName, info) =>
      let isUns := info.isUnsafe
      let axioms ← liftCoreM (Lean.collectAxioms declName)
      let disallowed := axioms.filter fun ax => !allowedStd.contains ax
      if isUns then violations := violations.push s!"[Tier 2] {userNm} is unsafe"
      if !disallowed.isEmpty then
        violations := violations.push s!"[Tier 2] {userNm} disallowed axioms: {disallowed.toList}"
      if !isUns && disallowed.isEmpty then
        IO.println s!"  [OK-T2] {userNm} : {axioms.toList}"

  -- Tier 3: Fail-closed compiler-override, unsafe, and extended meta/IO/partial source guard
  IO.println "=== Tier 3: Exported .lean Compiler-Override, Unsafe & Extended Meta/IO/Partial Source Guard ==="
  let pkgDir : System.FilePath := "PersuasiveCal"
  let entries ← pkgDir.readDir
  let mut leanFiles : Array System.FilePath := #["PersuasiveCal.lean", "scripts/specification_checks.lean"]
  for entry in entries do
    if entry.fileName.endsWith ".lean" then
      leanFiles := leanFiles.push entry.path
  if leanFiles.size != 10 then
    violations := violations.push
      s!"[Tier 3] expected exactly 10 non-exempt .lean files (8 modules + barrel + specification_checks), found {leanFiles.size}"
  let forbiddenIdents : List String := [
    "unsafe", "implemented_by", "csimp",
    "partial", "initialize", "builtin_initialize", "run_cmd",
    "opaque", "macro", "macro_rules", "syntax"
  ]
  let forbiddenAttrTokens : List String := ["implemented_by", "extern", "csimp"]
  for fp in leanFiles do
    let vBefore := violations.size
    let raw ← IO.FS.readFile fp
    let stripped := AuditHelpers.stripLeanCommentsAndStrings raw
    let toks := AuditHelpers.extractIdentTokens stripped
    for bad in forbiddenIdents do
      if toks.contains bad then
        violations := violations.push s!"[Tier 3] {fp}: forbidden token `{bad}`"
    if AuditHelpers.containsDottedPrefix stripped "IO" none then
      violations := violations.push s!"[Tier 3] {fp}: forbidden token `IO.`"
    if AuditHelpers.containsDottedPrefix stripped "Lean" (some "Elab") then
      violations := violations.push s!"[Tier 3] {fp}: forbidden token `Lean.Elab`"
    for blk in AuditHelpers.extractAttrBlocks stripped do
      let btoks := AuditHelpers.extractIdentTokens blk
      for bad in forbiddenAttrTokens do
        if btoks.contains bad then
          violations := violations.push s!"[Tier 3] {fp}: forbidden compiler attribute `[...{bad}...]`"
    if violations.size == vBefore then
      IO.println s!"  [OK-SRC] {fp} (0 unsafe/implemented_by/extern/csimp/partial/initialize/run_cmd/IO./Lean.Elab/opaque/macro/syntax)"

  if !violations.isEmpty then
    throwError m!"FAIL-CLOSED AUDIT FAILED:\n{String.intercalate "\n" violations.toList}"
  IO.println s!"AXIOM_AUDIT_PASS: Tier 0 (Statement.olean isolated: {stmtDirectCount} Init/Std/Mathlib direct imports, 0 own-pkg transitive, 0 user thms, {stmtIntThmCount} compiler-aux thms, {stmtNonIntCount}/{stmtTotalCount} decls), Tier 1a ({tier1aTargets.length} computable defs, std axioms), Tier 1b ({tier1bNoncompTargets.length} noncomputable spec defs, std axioms; 0 choice-free defs), Tier 2 ({tier2Targets.length} principal theorems across 7 proof modules), Tier 3 ({leanFiles.size} non-exempt .lean files clean)."
