import Lean
import LeanS7

open Lean

/-- Axioms a claimed theorem may depend on. Anything else (notably `sorryAx`) fails the audit. -/
def allowedAxioms : List Name := [`propext, `Classical.choice, `Quot.sound]

/-- Theorems the documentation relies on without naming them in a recognizable form
    (no underscore) or that are cited by name in reports rather than the docs. Each must
    exist as a theorem. Names that the docs do cite as `Namespace.name_with_underscore`
    are discovered from the docs themselves (see `docTheoremNames`). -/
def explicitTheorems : List Name :=
  [`LeanS7.coreProtocolAssurance,
   `LeanS7.Correlation.step_deliver_iff, `LeanS7.Correlation.scan_delivered,
   `LeanS7.Correlation.scan_tooManyStale, `LeanS7.Correlation.allocated_succ,
   `LeanS7.Correlation.allocated_injective_window,
   `LeanS7.Correlation.earlier_reply_not_delivered,
   `LeanS7.Correlation.Gate.submit_sequence, `LeanS7.Correlation.Gate.mayStart_unique,
   `LeanS7.Correlation.Gate.mayStart_after_earlier, `LeanS7.Correlation.Gate.finish_next,
   `LeanS7.Correlation.Gate.submit_not_next, `LeanS7.Correlation.Gate.submit_valid,
   `LeanS7.Correlation.Gate.finish_valid, `LeanS7.Correlation.Gate.pending_submit,
   `LeanS7.Correlation.Gate.pending_finish,
   `LeanS7.Chunking.counts_single, `LeanS7.MultiValidation.writeFits_single_request,
   `LeanS7.MultiValidation.chunkRanges_elements, `LeanS7.MultiValidation.chunkRanges_area,
   `LeanS7.MultiValidation.chunkRanges_bounds,
   `LeanS7.MultiValidation.counterTimer_chunk_addresses,
   `LeanS7.S7.counterTimer_wire_interval, `LeanS7.Chunking.ReadAssembly.nextStart_eq,
   -- Isolated S7comm Plus VLQ codecs (not part of coreProtocolAssurance).
   `LeanS7.Plus.Vlq.decodeUInt32List_encodeUInt32List,
   `LeanS7.Plus.Vlq.decodeInt32List_encodeInt32List,
   `LeanS7.Plus.Vlq.decodeUInt64List_encodeUInt64List,
   `LeanS7.Plus.Vlq.decodeInt64List_encodeInt64List,
   `LeanS7.Plus.Vlq.encodeUInt32List_length, `LeanS7.Plus.Vlq.encodeInt32List_length,
   `LeanS7.Plus.Vlq.encodeUInt64List_length, `LeanS7.Plus.Vlq.encodeInt64List_length,
   `LeanS7.Plus.Vlq.encodeUInt32_length_bounds, `LeanS7.Plus.Vlq.encodeInt32_length_bounds,
   `LeanS7.Plus.Vlq.encodeUInt64_length_bounds, `LeanS7.Plus.Vlq.encodeInt64_length_bounds,
   `LeanS7.Plus.Vlq.uint32Length_minimal, `LeanS7.Plus.Vlq.uint64Length_minimal,
   `LeanS7.Plus.Vlq.int32Length_shortest_except, `LeanS7.Plus.Vlq.int64Length_shortest_except,
   `LeanS7.Plus.Vlq.decodeUInt32List_eq_ok_iff, `LeanS7.Plus.Vlq.decodeInt32List_eq_ok_iff,
   `LeanS7.Plus.Vlq.decodeUInt64List_eq_ok_iff, `LeanS7.Plus.Vlq.decodeInt64List_eq_ok_iff,
   `LeanS7.Plus.Vlq.decodeUInt64Value_spec, `LeanS7.Plus.Vlq.decodeInt64Value_spec,
   `LeanS7.Plus.Vlq.decodeUInt32List_canonical, `LeanS7.Plus.Vlq.decodeInt32List_canonical,
   `LeanS7.Plus.Vlq.decodeUInt64List_canonical, `LeanS7.Plus.Vlq.decodeInt64List_canonical,
   `LeanS7.Plus.Vlq.decodeUInt32List_consumes, `LeanS7.Plus.Vlq.decodeInt32List_consumes,
   `LeanS7.Plus.Vlq.decodeUInt64List_consumes, `LeanS7.Plus.Vlq.decodeInt64List_consumes,
   `LeanS7.Plus.Vlq.readUInt32_surrounded, `LeanS7.Plus.Vlq.readInt32_surrounded,
   `LeanS7.Plus.Vlq.readUInt64_surrounded, `LeanS7.Plus.Vlq.readInt64_surrounded,
   `LeanS7.Plus.Vlq.readUInt32_bounded, `LeanS7.Plus.Vlq.readInt32_bounded,
   `LeanS7.Plus.Vlq.readUInt64_bounded, `LeanS7.Plus.Vlq.readInt64_bounded,
   `LeanS7.Plus.Vlq.encodeInt32List_neg64, `LeanS7.Plus.Vlq.decodeInt32List_neg64_short,
   `LeanS7.Plus.Vlq.encodeInt64List_neg2pow55_length,
   `LeanS7.Plus.Vlq.decodeInt64List_neg2pow55_short,
   `LeanS7.Plus.Vlq.decodeUInt32List_overlong_zero,
   -- LeanS7.CanonicalEncodingAssurance
   `LeanS7.ByteArray.append_extract_eq_iff,
   `LeanS7.uint32BE_ofWords,
   `LeanS7.uint64BE_ofDoubleWords,
   `LeanS7.Cursor.readUInt16BE_bytes,
   `LeanS7.Cursor.readUInt32BE_bytes,
   `LeanS7.Cursor.readUInt64BE_bytes,
   `LeanS7.ByteArray.splice_eq_iff,
   `LeanS7.Value.getUInt8_canonical,
   `LeanS7.Value.getUInt16_canonical,
   `LeanS7.Value.getUInt32_canonical,
   `LeanS7.Value.getUInt64_canonical,
   `LeanS7.Value.getInt8_canonical,
   `LeanS7.Value.getInt16_canonical,
   `LeanS7.Value.getInt32_canonical,
   `LeanS7.Value.getInt64_canonical,
   `LeanS7.Value.getReal_canonical_bits,
   `LeanS7.Value.getLReal_canonical_bits,
   `LeanS7.Value.decodeString_canonical_iff,
   `LeanS7.Value.decodeWString_canonical_iff,
   `LeanS7.TPKT.decode_canonical_iff,
   `LeanS7.TPKT.decode_injective,
   `LeanS7.S7.decodeJob_canonical_iff,
   `LeanS7.S7.decodeJob_injective,
   `LeanS7.S7.decodeResponse_canonical_iff,
   `LeanS7.S7.decodeResponse_injective,
   `LeanS7.S7.decodeUserDataResponse_canonical_iff,
   `LeanS7.S7.decodePlcDateTime_canonical_iff,
   `LeanS7.S7.decodeSetupCommunication_canonical_iff,
   `LeanS7.Protocol.decodeJob_canonical_iff,
   `LeanS7.Protocol.decodeResponse_canonical_iff,
   `LeanS7.COTP.decodeData_injective,
   `LeanS7.COTP.decodeConnectionConfirm_injective,
   `LeanS7.COTP.decodeDisconnectRequest_injective,
   `LeanS7.COTP.decodeParameters_injective,
   `LeanS7.S7.decodeEndUpload_canonical,
   `LeanS7.S7.decodeRequestDownloadAck_canonical,
   `LeanS7.S7.decodePlcControl_canonical,
   `LeanS7.S7.decodeSzlFirst_canonical,
   `LeanS7.S7.decodeSzl_canonical,
   `LeanS7.S7.decodeUploadFragment_canonical,
   `LeanS7.S7.decodeResponse_header,
   `LeanS7.S7.validateResponse_rejects_pduType,
   `LeanS7.S7.validateResponse_ackData,
   `LeanS7.S7.decodeDbWrite_ackData,
   `LeanS7.S7.decodeDbRead_ackData,
   `LeanS7.S7.decodeAreaRead_ackData,
   `LeanS7.S7.decodeAreaReadMany_ackData,
   `LeanS7.S7.decodeAreaWriteMany_ackData,
   `LeanS7.S7.decodeSetupCommunication_ackData,
   `LeanS7.S7.decodeStartUpload_ackData,
   `LeanS7.S7.decodeUploadFragment_ackData,
   `LeanS7.S7.decodeEndUpload_ackData,
   `LeanS7.S7.decodeRequestDownloadAck_ackData,
   `LeanS7.S7.validateAcknowledgement_exact,
   `LeanS7.S7.validateAcknowledgement_pduType,
   `LeanS7.S7.decodePlcControl_accepts_ack,
   `LeanS7.S7.decodeResponse_ackData_injective,
   `LeanS7.S7.decodeDbWrite_injective,
   `LeanS7.S7.decodeDbRead_injective,
   `LeanS7.S7.decodeAreaWriteMany_injective,
   `LeanS7.S7.decodeEndUpload_injective,
   `LeanS7.S7.decodeRequestDownloadAck_injective,
   `LeanS7.S7.decodeUploadFragment_injective,
   `LeanS7.TPKT.decode_not_injective,
   `LeanS7.S7.decodeJob_not_injective,
   `LeanS7.S7.decodeResponse_not_injective,
   `LeanS7.Protocol.decodeJob_not_injective,
   `LeanS7.S7.decodeDbWrite_rejects_ack,
   `LeanS7.S7.decodeDbWrite_ack_refusal,
   `LeanS7.S7.decodeSetupCommunication_not_injective,
   `LeanS7.S7.decodeAreaRead_counter_not_injective,
   `LeanS7.S7.decodeAreaReadMany_padding_not_injective,
   `LeanS7.S7.decodeAreaReadMany_failure_not_injective,
   `LeanS7.S7.decodeStartUpload_not_injective,
   `LeanS7.S7.decodePlcControl_not_injective,
   `LeanS7.S7.decodeUserDataResponse_not_injective,
   `LeanS7.S7.decodePlcDateTime_not_injective,
   `LeanS7.S7.decodePduReference_not_injective,
   `LeanS7.S7.decodeBlockCounts_not_injective,
   `LeanS7.S7.decodeBlockInfo_not_injective,
   `LeanS7.S7.parseCpuState_not_injective,
   `LeanS7.S7.decodeForceTable_not_injective,
   `LeanS7.Value.decodeString_not_injective,
   `LeanS7.Value.decodeWString_not_injective,
   `LeanS7.Value.getBit_not_injective,
   `LeanS7.Value.counterValue_not_injective,
   `LeanS7.Value.timerMilliseconds_not_injective,
   `LeanS7.COTP.negotiatedTpduSizeExponent_not_injective,
   `LeanS7.DbLayout.layoutTy_chain, `LeanS7.DbLayout.layoutFields_chain,
   `LeanS7.DbLayout.layoutDb_disjoint, `LeanS7.DbLayout.layoutDb_inside,
   `LeanS7.DbLayout.layoutDb_bits, `LeanS7.DbLayout.layoutDb_aligned,
   `LeanS7.DbLayout.layoutTy_shifted, `LeanS7.DbLayout.layoutFields_shifted,
   `LeanS7.DbLayout.layoutTy_struct, `LeanS7.DbLayout.layoutTy_elemArray,
   `LeanS7.DbLayout.layoutTy_structArray, `LeanS7.DbLayout.layoutTy_boolArray,
   `LeanS7.DbLayout.layoutFields_bool_bool, `LeanS7.DbLayout.layoutFields_bool_then_elem,
   `LeanS7.DbLayout.layoutFields_elem_then_bool,
   `LeanS7.IOPlan.Trace.log_pure, `LeanS7.IOPlan.Trace.bind_eq,
   `LeanS7.IOPlan.Trace.bind_none, `LeanS7.IOPlan.Trace.bind_some,
   `LeanS7.IOPlan.throughFirstFailure_prefix, `LeanS7.IOPlan.throughFirstFailure_all,
   `LeanS7.IOPlan.readAreaLoop_log, `LeanS7.IOPlan.readAreaLoop_complete,
   `LeanS7.IOPlan.readChunksLoop_log, `LeanS7.IOPlan.readChunksLoop_complete,
   `LeanS7.IOPlan.elementSize_pos, `LeanS7.IOPlan.writePlan_ranges,
   `LeanS7.IOPlan.writePlan_bytes, `LeanS7.IOPlan.writePlan_offset_slice,
   `LeanS7.IOPlan.writeAreaLoop_log, `LeanS7.IOPlan.writeAreaLoop_complete,
   `LeanS7.IOPlan.writeChunksLoop_log, `LeanS7.IOPlan.writeChunksLoop_complete]

/-- Documentation files whose backticked theorem names are checked. -/
def docFiles : List String := ["README.md", "docs/COMPLETENESS.md", "docs/RELEASE.md"]

/-- Namespaces tried, in order, when a doc cites a theorem relative to the project. -/
def docNamespaces : List String :=
  ["", "LeanS7.", "LeanS7.S7.", "LeanS7.Value.", "LeanS7.Correlation."]

/-- A backticked token that looks like a theorem name: dotted identifier whose last
    component starts with a lowercase letter and contains an underscore
    (`decodeEndUpload_contract`, `TPKT.decode_encode`). Constants such as `DATE_AND_TIME`
    and file names do not match. -/
def looksLikeTheorem (token : String) : Bool :=
  let allowed := token.all fun c => c.isAlphanum || c == '_' || c == '.'
  match (token.splitOn ".").getLast? with
  | some last =>
    allowed && !last.isEmpty && last.front.isLower && (last.splitOn "_").length > 1 &&
      (token.splitOn ".").all (· != "")
  | none => false

/-- Backticked tokens (odd positions of a split on the backtick), whitespace-free. -/
def backtickedTokens (text : String) : List String :=
  let pieces := text.splitOn "`"
  (pieces.zipIdx.filter (fun (_, index) => index % 2 == 1)).map (·.1)
    |>.filter (fun token => !token.isEmpty && !token.any Char.isWhitespace)

def resolveTheorem (env : Environment) (token : String) : Option Name :=
  docNamespaces.findSome? fun prefix_ =>
    let name := (prefix_ ++ token).toName
    match env.find? name with
    | some (.thmInfo _) => some name
    | _ => none

def isProjectModule (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx => (env.header.moduleNames[idx.toNat]!).getRoot == `LeanS7
  | none => false

unsafe def audit : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `LeanS7 }] {} 0
  let mut failures := 0
  let mut checked := 0
  for name in explicitTheorems do
    match env.find? name with
    | some (.thmInfo _) => pure ()
    | _ =>
      IO.eprintln s!"explicitly listed theorem missing (or not a theorem): {name}"
      failures := failures + 1
  let mut cited := 0
  for file in docFiles do
    let text ← IO.FS.readFile file
    for token in (backtickedTokens text).eraseDups do
      if looksLikeTheorem token then
        cited := cited + 1
        if (resolveTheorem env token).isNone then
          IO.eprintln s!"{file}: cited theorem `{token}` does not exist"
          failures := failures + 1
  for (name, info) in env.constants.toList do
    if isProjectModule env name then
      match info with
      | .thmInfo _ =>
        checked := checked + 1
        let (axioms, _) ← (collectAxioms name : CoreM (Array Name)).toIO { fileName := "<audit>", fileMap := default } { env }
        let bad := axioms.filter (fun a => !allowedAxioms.contains a)
        unless bad.isEmpty do
          IO.eprintln s!"{name} depends on disallowed axioms: {bad}"
          failures := failures + 1
      | _ => pure ()
  IO.println s!"axiom audit: {checked} theorems checked, {cited} documented names resolved, {failures} failures"
  return if failures == 0 then 0 else 1

unsafe def main : IO UInt32 := audit
