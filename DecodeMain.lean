import LeanS7

/-! Decoder oracle for differential testing (`integration/python_snap7_fuzz.py`).
Reads one request per line from stdin (`-` stands for empty hex) and prints one verdict per line:

  userdata REF GROUP SUB HEX   -> accept SEQUENCE MORE PAYLOADHEX
  upload REF HEX               -> accept LAST PAYLOADHEX
  read REF SIZE HEX            -> accept PAYLOADHEX         (DB area, SIZE bytes)
  blockcounts HEX              -> accept O F C SF SC DB SDB (payload of a USER_DATA response)
  blocklist HEX                -> accept NUMBER NUMBER ...
  blockinfo HEX                -> accept NUMBER MC7 LOAD LOCAL SBB CHECKSUM VERSION FLAGS LANGUAGE
  clock HEX                    -> accept YEAR MONTH DAY HOUR MINUTE SECOND MILLISECOND WEEKDAY
  tag STRICT HEX               -> accept DIALECT AREA DB OFFSET BIT DATATYPEHEX COUNT PLC4XHEX
                                  (HEX: a UTF-8 tag address; STRICT 1 or 0, as parse_tag's strict)
  noderender STRICT HEX        -> accept NODES7HEX       (the tag's nodeS7 text, as python-snap7's
                                  _render_nodes7 writes it; reject for a tag nodeS7 cannot name)
  dbspec HEX                   -> accept NAMEHEX:INDEXHEX:TYPEHEX:OFFSET ...
                                  (python-snap7's parse_specification on the UTF-8 text HEX, in order;
                                  OFFSET Row.get_value's BYTE or BYTE.BIT, `-` when it refuses the index)
  logo HEX DATAHEX             -> accept KIND START OFFSET SIZE RENDERHEX VALUE
                                  (HEX: a UTF-8 LOGO! VM address; VALUE: Logo.read() on DATAHEX, `-`
                                  when DATAHEX is not SIZE bytes)
  logowrite HEX VALUE CURHEX   -> accept OFFSET DATAHEX  (Logo.write(): the DB 1 bytes written for VALUE, CURHEX
                                  the byte a bit write reads first; reject for an address or value refused)
  partner HEX                  -> accept PDUREF SEQUENCE DUREF LAST RID BLOCKLENGTH PAYLOADHEX
                                  (a BSEND data frame; LAST 1 for the last data unit, BLOCKLENGTH `-` when absent)
  partnerack HEX               -> accept PDUREF SEQUENCE ERRORCODE
  bsendrecv COUNTER HEX,HEX... -> accept OUTCOME ACKS COUNTER  (Partner._b_recv_loop on these frames; OUTCOME
                                  block:HEX, usend or incomplete; ACKS PDUREF.SEQ,... or `-`; reject when a frame
                                  is not a strict BSEND or USEND frame, `error` when the loop raises)
  usend HEX                    -> accept PDUREF RID ITEMHEX ...  (a USEND frame, one to four data blocks, `-` empty)
  ppiframe HEX                 -> accept TYPE DST SRC CTL PAYLOADHEX  (python-snap7's PPI decode_frame; TYPE
                                  sc, sd1, sd2 or sd3; SC has `- - - -`)
  ppiread HEX                  -> accept TYPE DST SRC CTL PAYLOADHEX RESTHEX  (PPITransport._read_frame on the
                                  byte stream HEX: one frame and the bytes left after it), or
                                  accept error timeout|protocol RESTHEX when it raises
  ppiexchange STATION LOCAL RETRIES PDUHEX STREAMHEX -> accept WRITES RESULT RESTHEX  (PPITransport.exchange of
                                  PDUHEX with the serial port reading STREAMHEX; WRITES the frames written, comma-
                                  separated, or `-`; RESULT ok:PAYLOADHEX, connection, protocol or value)
  ppireq read REF AREA START COUNT PDU | ppireq write REF AREA START DATAHEX PDU -> accept HEX  (the S7 PDU
                                  PPIClient.read_area or write_area sends; AREA s sm ai aq i q m v c t)
  dcpidentify DSTHEX SRCHEX XID -> accept HEX  (the DCP Identify request pnio-dcp sends to DSTHEX)
  dcpresponse MACHEX XID HEX   -> accept device NAMEHEX IPHEX NETMASKHEX GATEWAYHEX FAMILYHEX MACHEX  (the Device
                                  python-snap7's discovery makes of the Ethernet frame HEX received by MACHEX after
                                  request XID), accept ignored for a response to another request, or reject
  serverjob CPU CLOCK AREAS HEX,HEX,... -> accept SENT;SENT;... CPU AREAS
                                  (python-snap7's server answering one client's PDUs in turn, as _handle_client does;
                                  SENT the frames sent for each, `+`-joined hex, or `-` for none; CPU the CPU state
                                  0, 4 or 8; CLOCK Y.MO.D.H.MI.S.MS.WEEKDAY what datetime.now() reads; AREAS
                                  CODE.INDEX.RO.DATAHEX,... or `-`, the registered areas; CPU and AREAS at the end)
  serversession CPU CLOCK AREAS HEX -> accept HEX CPU AREAS  (python-snap7's Server._handle_client on the bytes HEX
                                  one client sends over TCP: what the server sends back, then the CPU state and
                                  areas when the connection ends; CPU, CLOCK and AREAS as for serverjob)
  ppiencode KIND DST SRC CTL HEX -> accept HEX  (python-snap7's encode_sd1, encode_sd2 or encode_sd3; KIND sd1,
                                  sd2 or sd3; sd1 ignores HEX)
  diagbuf HEX                  -> accept EVENTID:INFOHEX:TIMESTAMPHEX ...
                                  (HEX: an SZL 0x00A0 payload as python-snap7's read_szl returns it,
                                  LENTHDR and N_DR then the records)
  szlrecord HEX                -> accept TYPE:SERIAL:AS:COPYRIGHT:MODULE STATE PDU:CONN:MPI:BUS
                                  CODE:V1:V2:V3 SCHAL:PAR:REL:BART:ANL   (python-snap7's typed SZL
                                  getters on one read_szl payload; STATE is run, stop, unknown or raise)
  value TYPE HEX               -> accept FIELD ...
                                  (TYPE date, tod, ltod, ldt, char, wchar: one number; time, ltime: a signed
                                  number; s5time: milliseconds; dt: YEAR MONTH DAY HOUR MINUTE SECOND MS WEEKDAY;
                                  dtl: YEAR MONTH DAY WEEKDAY HOUR MINUTE SECOND NS)
  tagvalue TYPE COUNT BIT HEX  -> accept VALUE ...         (python-snap7's decode_tag on a DB tag; BOOL 0/1,
                                  numbers as numbers, REAL/LREAL as their bits, DT and DTL as `value` fields
                                  joined by `:`)
  tagencode TYPE COUNT BIT CURHEX VALUES -> accept HEX       (python-snap7's encode_tag; VALUES comma-separated
                                  in tagvalue's form, CURHEX the bytes the tag holds now; strings as the hex
                                  of their bytes, WSTRING of its UTF-16BE units, `-` for empty)
  optimize GAP BLOCK PDU MAX ITEMS -> accept PACKET ...
                                  (python-snap7's read optimizer; ITEMS `A.D.O.B.L,...` or `-`, item index =
                                  position; PACKET `/`-separated blocks `AREA.DB.START.LENGTH.INDEX+INDEX...`)

  enc readclock REF | listblocks REF | listblocksoftype REF TYPE | blockinfo REF TYPE NUMBER
  enc szl REF ID INDEX | szlnext REF SEQUENCE | dbread REF DB START SIZE
                               -> accept HEX (the encoded request PDU)
  enc download REF TYPE NUMBER LOADSIZE MC7SIZE | dlfrag REF LAST HEXPAYLOAD | dlended REF
  enc insert REF TYPE NUMBER
  enc routedcr REF LOCALTSAP SUBNET1 SUBNET2 ADDRESSHEX TARGETTSAP TPDUEXP -> accept HEX (a routed COTP CR)
  routedtsap HEX               -> accept SUBNET1 SUBNET2 ADDRESSHEX TARGETTSAP (a routed called TSAP)
  dlreq FUNCTION TYPE NUMBER HEX -> accept (a PLC-sent download service job validates)
  enc startupload REF TYPE NUMBER | upload REF ID | endupload REF ID | plcstop REF | plchot REF | plccold REF | compress REF | copyramrom REF
  startupresp REF HEX | endupresp REF HEX | ctrlresp REF FUNCTION HEX -> accept (PLC acknowledgement decodes)

Anything the decoders refuse prints `reject`. Not part of the library import graph. -/

open LeanS7

private def hexValue (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

private def fromHex (text : String) : Option ByteArray :=
  let digits := (if text == "-" then "" else text).toList
  if digits.length % 2 != 0 then none
  else
    let rec go : List Char → ByteArray → Option ByteArray
      | high :: low :: rest, acc => do
        let h ← hexValue high
        let l ← hexValue low
        go rest (acc.push (UInt8.ofNat (h * 16 + l)))
      | _, acc => some acc
    go digits ByteArray.empty

private def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n) else Char.ofNat ('a'.toNat + n - 10)

private def toHex (data : ByteArray) : String :=
  String.ofList <| data.toList.flatMap fun byte =>
    [hexDigit (byte.toNat / 16), hexDigit (byte.toNat % 16)]

private def tagOf (datatype : String) (count bit : Nat) : TagAddress.Tag :=
  { area := .db, db := 1, offset := 0, bit := bit, datatype := datatype.toList, count := count }

private def signedTypes : List String := ["SINT", "INT", "DINT", "LINT", "TIME", "LTIME"]

private def parseScalar (datatype text : String) : Option TagValue.Scalar :=
  if datatype == "BOOL" then
    match text with
    | "0" => some (.bool false)
    | "1" => some (.bool true)
    | _ => none
  else if datatype.startsWith "STRING[" || datatype.startsWith "FSTRING[" then
    (fromHex text).map fun b => .chars b.toList
  else if datatype.startsWith "WSTRING[" then
    (fromHex text).bind fun b =>
      let l := b.toList
      if l.length % 2 = 0 then some (.wchars (TagValue.units l)) else none
  else if signedTypes.contains datatype then (text.toInt?).map .int
  else if datatype == "DT" then
    match (text.splitOn ":").mapM String.toNat? with
    | some [y, mo, d, h, mi, s, ms, wd] => some (.dt ⟨y, mo, d, h, mi, s, ms, wd⟩)
    | _ => none
  else if datatype == "DTL" then
    match (text.splitOn ":").mapM String.toNat? with
    | some [y, mo, d, wd, h, mi, s, ns] => some (.dtl ⟨y, mo, d, wd, h, mi, s, ns⟩)
    | _ => none
  else (text.toNat?).map .nat

private def verdict (fields : List String) : String := String.intercalate " " ("accept" :: fields)

private def bytesHex (bytes : List UInt8) : String :=
  if bytes.isEmpty then "-" else toHex (ByteArray.mk bytes.toArray)

private def ppiFields : Ppi.Frame → List String
  | .sc => ["sc", "-", "-", "-", "-"]
  | .sd1 d s c => ["sd1", toString d, toString s, toString c, "-"]
  | .sd2 d s c p => ["sd2", toString d, toString s, toString c, bytesHex p]
  | .sd3 d s c p => ["sd3", toString d, toString s, toString c, bytesHex p]


private def encoded (result : Except EncodeError ByteArray) : String :=
  match result with
  | .ok pdu => verdict [toHex pdu]
  | .error _ => "reject"

private def runEncode (parts : List String) : String :=
  let n (text : String) : Option Nat := text.toNat?
  match parts with
  | ["readclock", r] =>
    match n r with
    | some r => encoded (S7.encodeReadClock (UInt16.ofNat r))
    | none => "reject"
  | ["listblocks", r] =>
    match n r with
    | some r => encoded (S7.encodeListBlocks (UInt16.ofNat r))
    | none => "reject"
  | ["listblocksoftype", r, t] =>
    match n r, n t with
    | some r, some t =>
      match S7.BlockType.ofCode (UInt8.ofNat t) with
      | some blockType => encoded (S7.encodeListBlocksOfType (UInt16.ofNat r) blockType)
      | none => "reject"
    | _, _ => "reject"
  | ["blockinfo", r, t, number] =>
    match n r, n t, n number with
    | some r, some t, some number =>
      match S7.BlockType.ofCode (UInt8.ofNat t) with
      | some blockType => encoded (S7.encodeGetBlockInfo (UInt16.ofNat r) blockType number)
      | none => "reject"
    | _, _, _ => "reject"
  | ["szl", r, id, index] =>
    match n r, n id, n index with
    | some r, some id, some index =>
      encoded (S7.encodeReadSzl (UInt16.ofNat r) (UInt16.ofNat id) (UInt16.ofNat index))
    | _, _, _ => "reject"
  | ["szlnext", r, sequence] =>
    match n r, n sequence with
    | some r, some sequence => encoded (S7.encodeReadSzlContinuation (UInt16.ofNat r) (UInt8.ofNat sequence))
    | _, _ => "reject"
  | ["download", r, t, number, load, mc7] =>
    match n r, n t, n number, n load, n mc7 with
    | some r, some t, some number, some load, some mc7 =>
      match S7.BlockType.ofCode (UInt8.ofNat t) with
      | some blockType => encoded (S7.encodeRequestDownload (UInt16.ofNat r) blockType number load mc7)
      | none => "reject"
    | _, _, _, _, _ => "reject"
  | ["dlfrag", r, last, hex] =>
    match n r, n last, fromHex hex with
    | some r, some last, some payload =>
      encoded (S7.encodeDownloadFragmentResponse (UInt16.ofNat r) (last != 0) payload)
    | _, _, _ => "reject"
  | ["startupload", r, t, number] =>
    match n r, n t, n number with
    | some r, some t, some number =>
      match S7.BlockType.ofCode (UInt8.ofNat t) with
      | some blockType => encoded (S7.encodeStartUpload (UInt16.ofNat r) blockType number)
      | none => "reject"
    | _, _, _ => "reject"
  | ["upload", r, id] =>
    match n r, n id with
    | some r, some id => encoded (S7.encodeUpload (UInt16.ofNat r) (UInt8.ofNat id))
    | _, _ => "reject"
  | ["endupload", r, id] =>
    match n r, n id with
    | some r, some id => encoded (S7.encodeEndUpload (UInt16.ofNat r) (UInt8.ofNat id))
    | _, _ => "reject"
  | ["compress", r] =>
    match n r with
    | some r => encoded (S7.encodeCompress (UInt16.ofNat r))
    | none => "reject"
  | ["copyramrom", r] =>
    match n r with
    | some r => encoded (S7.encodeCopyRamToRom (UInt16.ofNat r))
    | none => "reject"
  | ["plcstop", r] =>
    match n r with
    | some r => encoded (S7.encodePlcStop (UInt16.ofNat r))
    | none => "reject"
  | ["plchot", r] =>
    match n r with
    | some r => encoded (S7.encodePlcHotStart (UInt16.ofNat r))
    | none => "reject"
  | ["plccold", r] =>
    match n r with
    | some r => encoded (S7.encodePlcColdStart (UInt16.ofNat r))
    | none => "reject"
  | ["dlended", r] =>
    match n r with
    | some r => encoded (S7.encodeDownloadEndedResponse (UInt16.ofNat r))
    | none => "reject"
  | ["insert", r, t, number] =>
    match n r, n t, n number with
    | some r, some t, some number =>
      match S7.BlockType.ofCode (UInt8.ofNat t) with
      | some blockType => encoded (S7.encodeInsertBlock (UInt16.ofNat r) blockType number)
      | none => "reject"
    | _, _, _ => "reject"
  | ["dbread", r, db, start, size] =>
    match n r, n db, n start, n size with
    | some r, some db, some start, some size =>
      encoded (S7.encodeDbRead (UInt16.ofNat r) { dbNumber := UInt16.ofNat db, start, size })
    | _, _, _, _ => "reject"
  | _ => "reject"

private def run (line : String) : String :=
  let parts := (line.splitOn " ").filter (· != "")
  let payload (text : String) : Option ByteArray := fromHex text
  match parts with
  | ["enc", "routedcr", r, localTsap, first, second, address, tsap, exponent] =>
    match r.toNat?, localTsap.toNat?, first.toNat?, second.toNat?, payload address, tsap.toNat?, exponent.toNat? with
    | some r, some l, some a, some b, some addr, some t, some e =>
      let target : Routing.Target := ⟨a, b, addr.toList, t⟩
      if target.valid then
        verdict [toHex (ByteArray.mk (Routing.encodeRoutedConnectionRequest r l target (UInt8.ofNat e)).toArray)]
      else "reject"
    | _, _, _, _, _, _, _ => "reject"
  | "enc" :: rest => runEncode rest
  | ["userdata", reference, group, sub, hex] =>
    match reference.toNat?, group.toNat?, sub.toNat?, payload hex with
    | some r, some g, some s, some pdu =>
      match S7.decodeUserDataResponse (UInt16.ofNat r) (UInt8.ofNat g) (UInt8.ofNat s) pdu with
      | .ok response => verdict [toString response.sequence, if response.hasMoreData then "1" else "0",
          toHex response.payload]
      | .error _ => "reject"
    | _, _, _, _ => "reject"
  | ["dlreq", function, t, number, hex] =>
    match function.toNat?, t.toNat?, number.toNat?, payload hex with
    | some f, some t, some number, some pdu =>
      match S7.BlockType.ofCode (UInt8.ofNat t), S7.decodeJobPdu pdu with
      | some blockType, .ok job =>
        match S7.validateDownloadServiceRequest job (UInt8.ofNat f) blockType number with
        | .ok _ => verdict []
        | .error _ => "reject"
      | _, _ => "reject"
    | _, _, _, _ => "reject"
  | ["startupresp", reference, hex] =>
    match reference.toNat?, payload hex with
    | some r, some pdu =>
      match S7.decodeResponse pdu with
      | .error _ => "reject"
      | .ok response =>
        match S7.decodeStartUpload (UInt16.ofNat r) response with
        | .ok start => verdict [toString start.uploadId, match start.loadSize with
            | some size => toString size
            | none => "-"]
        | .error _ => "reject"
    | _, _ => "reject"
  | ["endupresp", reference, hex] =>
    match reference.toNat?, payload hex with
    | some r, some pdu =>
      match S7.decodeResponse pdu with
      | .error _ => "reject"
      | .ok response =>
        match S7.decodeEndUpload (UInt16.ofNat r) response with
        | .ok _ => verdict []
        | .error _ => "reject"
    | _, _ => "reject"
  | ["ctrlresp", reference, function, hex] =>
    match reference.toNat?, function.toNat?, payload hex with
    | some r, some f, some pdu =>
      match S7.decodeResponse pdu with
      | .error _ => "reject"
      | .ok response =>
        match S7.decodePlcControl (UInt16.ofNat r) (UInt8.ofNat f) response with
        | .ok _ => verdict []
        | .error _ => "reject"
    | _, _, _ => "reject"
  | ["upload", reference, hex] =>
    match reference.toNat?, payload hex with
    | some r, some pdu =>
      match S7.decodeResponse pdu with
      | .error _ => "reject"
      | .ok response =>
        match S7.decodeUploadFragment (UInt16.ofNat r) response with
        | .ok fragment => verdict [if fragment.isLast then "1" else "0", toHex fragment.data]
        | .error _ => "reject"
    | _, _ => "reject"
  | ["read", reference, size, hex] =>
    match reference.toNat?, size.toNat?, payload hex with
    | some r, some n, some pdu =>
      match S7.decodeResponse pdu with
      | .error _ => "reject"
      | .ok response =>
        match S7.decodeAreaRead (UInt16.ofNat r) .dataBlocks n response with
        | .ok data => verdict [toHex data]
        | .error _ => "reject"
    | _, _, _ => "reject"
  | ["blockcounts", hex] =>
    match payload hex with
    | some data =>
      match S7.decodeBlockCounts data with
      | .ok c => verdict [toString c.organizationBlocks, toString c.functionBlocks, toString c.functions,
          toString c.systemFunctionBlocks, toString c.systemFunctions, toString c.dataBlocks,
          toString c.systemDataBlocks]
      | .error _ => "reject"
    | none => "reject"
  | ["blocklist", hex] =>
    match payload hex with
    | some data =>
      match S7.decodeBlockEntries data with
      | .ok entries => verdict (entries.toList.map fun e => toString e.number)
      | .error _ => "reject"
    | none => "reject"
  | ["blockinfo", hex] =>
    match payload hex with
    | some data =>
      match S7.decodeBlockInfo data with
      | .ok i => verdict [toString i.number, toString i.mc7Size, toString i.loadSize,
          toString i.localDataSize, toString i.sbbSize, toString i.checksum, toString i.version,
          toString i.flags, toString i.language]
      | .error _ => "reject"
    | none => "reject"
  | ["clock", hex] =>
    match payload hex with
    | some data =>
      match S7.decodePlcDateTime data with
      | .ok t => verdict [toString t.year, toString t.month, toString t.day, toString t.hour,
          toString t.minute, toString t.second, toString t.millisecond, toString t.weekday]
      | .error _ => "reject"
    | none => "reject"
  | ["tag", strict, hex] =>
    match payload hex >>= String.fromUTF8? with
    | some address =>
      match TagAddress.parseTag address.toList (strict == "1") with
      | .ok (dialect, t) =>
        let text (cs : List Char) := toHex (String.ofList cs).toUTF8
        let area := match t.area with
          | .db => "DB" | .marker => "MK" | .input => "PE" | .output => "PA"
        verdict [if dialect == .plc4x then "plc4x" else "nodes7", area, toString t.db, toString t.offset,
          toString t.bit, text t.datatype, toString t.count, text (TagAddress.renderPlc4x t)]
      | .error _ => "reject"
    | none => "reject"
  | ["noderender", strict, hex] =>
    match payload hex >>= String.fromUTF8? with
    | some address =>
      match TagAddress.parseTag address.toList (strict == "1") with
      | .ok (_, t) => match TagAddress.renderNodeS7? t with
        | some text => verdict [toHex (String.ofList text).toUTF8]
        | none => "reject"
      | .error _ => "reject"
    | none => "reject"
  | ["dbspec", hex] =>
    match payload hex >>= String.fromUTF8? with
    | some text =>
      let h (cs : List Char) := if cs.isEmpty then "-" else toHex (String.ofList cs).toUTF8
      let off (e : DbSpec.Entry) := match DbSpec.rowOffset e with
        | some (b, some bit) => s!"{b}.{bit}"
        | some (b, none) => toString b
        | none => "-"
      verdict ((DbSpec.parseSpecification text.toList).map fun e =>
        s!"{h e.name}:{h e.index}:{h e.type}:{off e}")
    | none => "reject"
  | ["logo", hex, dataHex] =>
    match payload hex >>= String.fromUTF8?, payload dataHex with
    | some address, some data =>
      match Logo.parseVm address.toList with
      | .ok a =>
        let kind := match a.kind with
          | .bit => "bit" | .byte => "byte" | .word => "word" | .dword => "dword"
        let (offset, size) := a.access
        let value := match Logo.decodeVm a data.toList with
          | some v => toString v
          | none => "-"
        verdict [kind, toString a.start, toString offset, toString size,
          toHex (String.ofList (Logo.renderVm a)).toUTF8, value]
      | .error _ => "reject"
    | _, _ => "reject"
  | ["logowrite", hex, value, curHex] =>
    match payload hex >>= String.fromUTF8?, value.toInt?, payload curHex with
    | some address, some v, some cur =>
      match Logo.parseVm address.toList, cur.toList with
      | .ok a, [c] =>
        match Logo.encodeVm a v c with
        | some data => verdict [toString a.access.1, toHex (ByteArray.mk data.toArray)]
        | none => "reject"
      | _, _ => "reject"
    | _, _, _ => "reject"
  | ["partner", hex] =>
    match payload hex with
    | some data =>
      match Partner.decodeBsend data.toList with
      | .ok u => verdict [toString u.pduRef, toString u.sequence, toString u.duRef, if u.last then "1" else "0",
          toString u.rId, (u.blockLength.map toString).getD "-", toHex (ByteArray.mk u.payload.toArray)]
      | .error _ => "reject"
    | none => "reject"
  | ["bsendrecv", counter, frames] =>
    let parsed := (if frames == "-" then [] else frames.splitOn ",").mapM fun h => do
      let data ← payload h
      match Partner.decodeBsend data.toList, Partner.decodeUsend data.toList with
      | .ok u, _ => some (Partner.Frame.bsend u)
      | _, .ok f => some (Partner.Frame.usend f)
      | _, _ => none
    match parsed, counter.toNat? with
    | some fs, some c =>
      match Partner.recvLoop (.init c) fs with
      | .ok (outcome, st) =>
        let o := match outcome with
          | .block d => "block:" ++ (if d.isEmpty then "-" else toHex (ByteArray.mk d.toArray))
          | .usend _ => "usend"
          | .incomplete => "incomplete"
        let acks := if st.acks.isEmpty then "-" else ",".intercalate (st.acks.map fun (r, q) => s!"{r}.{q}")
        verdict [o, acks, toString st.counter]
      | .error _ => "accept error"
    | _, _ => "reject"
  | ["ppiframe", hex] =>
    match payload hex with
    | some data =>
      match Ppi.decodeFrame data.toList with
      | .ok f => verdict (ppiFields f)
      | .error _ => "reject"
    | none => "reject"
  | ["ppiread", hex] =>
    match payload hex with
    | some data =>
      match Ppi.readFrame data.toList with
      | (.ok f, rest) => verdict (ppiFields f ++ [bytesHex rest])
      | (.error e, rest) =>
        verdict ["error", (match e with | .timeout => "timeout" | .protocol => "protocol"), bytesHex rest]
    | none => "reject"
  | ["ppiencode", kind, dst, src, ctl, hex] =>
    match payload hex, dst.toNat?, src.toNat?, ctl.toNat? with
    | some data, some d, some s, some c =>
      let r := match kind with
        | "sd1" => Ppi.encodeSd1 d s c
        | "sd2" => Ppi.encodeSd2 d s c data.toList
        | "sd3" => Ppi.encodeSd3 d s c data.toList
        | _ => .error "unknown kind"
      match r with
      | .ok bytes => verdict [bytesHex bytes]
      | .error _ => "reject"
    | _, _, _, _ => "reject"
  | ["ppiexchange", station, localStation, retries, pduHex, streamHex] =>
    match station.toNat?, localStation.toNat?, retries.toNat?, payload pduHex, payload streamHex with
    | some st, some lo, some r, some pdu, some stream =>
      let (w, result, rest) := Ppi.exchange ⟨st, lo, r⟩ pdu.toList stream.toList
      let writes := if w.isEmpty then "-" else ",".intercalate (w.map bytesHex)
      let res := match result with
        | .ok p => "ok:" ++ bytesHex p
        | .error .connection => "connection"
        | .error .protocol => "protocol"
        | .error .value => "value"
      verdict [writes, res, bytesHex rest]
    | _, _, _, _, _ => "reject"
  | ["ppireq", op, ref, area, start, arg, pdu] =>
    let area? : Option Ppi.Area := match area with
      | "s" => some .s | "sm" => some .sm | "ai" => some .ai | "aq" => some .aq | "i" => some .i
      | "q" => some .q | "m" => some .m | "v" => some .v | "c" => some .c | "t" => some .t | _ => none
    match ref.toNat?, area?, start.toNat?, pdu.toNat? with
    | some r, some a, some st, some p =>
      let result := match op, arg.toNat?, payload arg with
        | "read", some count, _ => Ppi.readRequest r a st count p
        | "write", _, some data => Ppi.writeRequest r a st data.toList p
        | _, _, _ => .error "bad request"
      match result with
      | .ok bytes => verdict [bytesHex bytes]
      | .error _ => "reject"
    | _, _, _, _ => "reject"
  | ["dcpidentify", dstHex, srcHex, xid] =>
    match payload dstHex, payload srcHex, xid.toNat? with
    | some dst, some src, some x =>
      if dst.size = 6 ∧ src.size = 6 ∧ x < 2 ^ 32 then
        verdict [bytesHex (Discovery.encodeIdentifyRequest dst.toList src.toList x)]
      else "reject"
    | _, _, _ => "reject"
  | ["dcpresponse", macHex, xid, hex] =>
    match payload macHex, xid.toNat?, payload hex with
    | some mac, some x, some data =>
      match Discovery.responseFor mac.toList x data.toList with
      | .ok none => "accept ignored"
      | .ok (some f) =>
        match Discovery.deviceOf f with
        | .ok d => verdict (["device"] ++ [d.name, d.ip, d.netmask, d.gateway, d.family, d.mac].map bytesHex)
        | .error _ => "reject"
      | .error _ => "reject"
    | _, _, _ => "reject"
  | ["serverjob", cpuText, clockText, areas, hex] =>
    let parseArea (text : String) : Option Server.Area :=
      match text.splitOn "." with
      | [code, index, ro, dataHex] => do
        let c ← code.toNat?
        let i ← index.toNat?
        let d ← payload dataHex
        pure ⟨UInt8.ofNat c, i, d.toList, ro == "1"⟩
      | _ => none
    let showAreas (m : Server.Memory) : String :=
      if m.isEmpty then "-" else ",".intercalate (m.map fun a =>
        s!"{a.code.toNat}.{a.index}.{if a.readOnly then 1 else 0}.{bytesHex a.data}")
    let clock : Option Server.Clock :=
      match (clockText.splitOn ".").mapM String.toNat? with
      | some [y, mo, d, h, mi, s, ms, wd] => some ⟨y, mo, d, h, mi, s, ms, wd⟩
      | _ => none
    match (if areas == "-" then some [] else (areas.splitOn ",").mapM parseArea),
        (hex.splitOn ",").mapM fun h => if h == "-" then some ByteArray.empty else payload h,
        cpuText.toNat?, clock with
    | some m, some pdus, some cpu, some now =>
      let (sent, s) := pdus.foldl (fun (acc : List String × Server.State) pdu =>
        let (frames, s') := Server.serve now acc.2 pdu.toList
        (acc.1 ++ [if frames.isEmpty then "-" else "+".intercalate (frames.map bytesHex)], s'))
        ([], { cpu := UInt8.ofNat cpu, mem := m })
      verdict [";".intercalate sent, toString s.cpu.toNat, showAreas s.mem]
    | _, _, _, _ => "reject"
  | ["serversession", cpuText, clockText, areas, hex] =>
    let parseArea (text : String) : Option Server.Area :=
      match text.splitOn "." with
      | [code, index, ro, dataHex] => do
        let c ← code.toNat?
        let i ← index.toNat?
        let d ← payload dataHex
        pure ⟨UInt8.ofNat c, i, d.toList, ro == "1"⟩
      | _ => none
    let showAreas (m : Server.Memory) : String :=
      if m.isEmpty then "-" else ",".intercalate (m.map fun a =>
        s!"{a.code.toNat}.{a.index}.{if a.readOnly then 1 else 0}.{bytesHex a.data}")
    let clock : Option Server.Clock :=
      match (clockText.splitOn ".").mapM String.toNat? with
      | some [y, mo, d, h, mi, s, ms, wd] => some ⟨y, mo, d, h, mi, s, ms, wd⟩
      | _ => none
    match (if areas == "-" then some [] else (areas.splitOn ",").mapM parseArea), payload hex,
        cpuText.toNat?, clock with
    | some m, some stream, some cpu, some now =>
      let (out, s) := Server.session now { cpu := UInt8.ofNat cpu, mem := m } stream.toList
      verdict [bytesHex out, toString s.cpu.toNat, showAreas s.mem]
    | _, _, _, _ => "reject"
  | ["usend", hex] =>
    match payload hex with
    | some data =>
      match Partner.decodeUsend data.toList with
      | .ok f => verdict ([toString f.pduRef, toString f.rId] ++
          f.items.map fun x => if x.isEmpty then "-" else toHex (ByteArray.mk x.toArray))
      | .error _ => "reject"
    | none => "reject"
  | ["szlrecord", hex] =>
    match payload hex with
    | some b =>
      let d := b.toList
      let c := SzlRecords.cpuInfo d
      let state := match SzlRecords.cpuState d with
        | none => "raise" | some .run => "run" | some .stop => "stop" | some .unknown => "unknown"
      let cp := SzlRecords.cpInfo d
      let o := SzlRecords.orderCode d
      let p := SzlRecords.protection d
      verdict [":".intercalate ([c.moduleTypeName, c.serialNumber, c.asName, c.copyright, c.moduleName].map bytesHex),
        state, s!"{cp.maxPduLength}:{cp.maxConnections}:{cp.maxMpiRate}:{cp.maxBusRate}",
        s!"{bytesHex o.code}:{o.v1}:{o.v2}:{o.v3}",
        s!"{p.schSchal}:{p.schPar}:{p.schRel}:{p.bartSch}:{p.anlSch}"]
    | none => "reject"
  | ["diagbuf", hex] =>
    match payload hex with
    | some data =>
      if data.size < 4 then "reject" else
      let word (i : Nat) : UInt16 := UInt16.ofNat (data.get! i).toNat * 256 + UInt16.ofNat (data.get! (i + 1)).toNat
      let szl : S7.Szl := S7.Szl.mk 0x00A0 0 (word 0) (word 2) (data.extract 4 data.size)
      match Diagnostic.parseDiagnosticBuffer szl with
      | .ok es => verdict (es.map fun e => s!"{e.eventId}:{toHex (ByteArray.mk e.info.toArray)}:{toHex (ByteArray.mk e.timestamp.toArray)}")
      | .error _ => "reject"
    | none => "reject"
  | ["value", kind, hex] =>
    match payload hex with
    | none => "reject"
    | some data =>
      let b := data.toList
      let nat (r : Option Nat) : String := match r with | some n => verdict [toString n] | none => "reject"
      let int (r : Option Int) : String := match r with | some n => verdict [toString n] | none => "reject"
      match kind with
      | "date" => nat (DateTime.decodeDate b)
      | "tod" => nat (DateTime.decodeTod b)
      | "ltod" => nat (DateTime.decodeLtod b)
      | "ldt" => nat (DateTime.decodeLdt b)
      | "char" => nat (DateTime.decodeChar b)
      | "wchar" => nat (DateTime.decodeWChar b)
      | "s5time" => nat (DateTime.decodeS5Time b)
      | "time" => int (DateTime.decodeTime b)
      | "ltime" => int (DateTime.decodeLTime b)
      | "dt" => match DateTime.decodeDt b with
        | some v => verdict ([v.year, v.month, v.day, v.hour, v.minute, v.second, v.millisecond, v.weekday].map toString)
        | none => "reject"
      | "dtl" => match DateTime.decodeDtl b with
        | some v => verdict ([v.year, v.month, v.day, v.weekday, v.hour, v.minute, v.second, v.nanosecond].map toString)
        | none => "reject"
      | _ => "reject"
  | ["routedtsap", hex] =>
    match payload hex with
    | some data =>
      match Routing.decodeCalledTsap data.toList with
      | some t => verdict [toString t.subnetFirst, toString t.subnetSecond, toHex (ByteArray.mk t.address.toArray),
          toString t.tsap]
      | none => "reject"
    | none => "reject"
  | ["tagvalue", datatype, count, bit, hex] =>
    match count.toNat?, bit.toNat?, payload hex with
    | some count, some bit, some data =>
      match TagValue.decodeTag (tagOf datatype count bit) data.toList with
      | some values => verdict (values.map TagValue.Scalar.text)
      | none => "reject"
    | _, _, _ => "reject"
  | ["tagencode", datatype, count, bit, current, values] =>
    match count.toNat?, bit.toNat?, payload current, (values.splitOn ",").mapM (parseScalar datatype) with
    | some count, some bit, some current, some values =>
      match TagValue.encodeTag (tagOf datatype count bit) current.toList values with
      | some bytes => verdict [toHex ⟨bytes.toArray⟩]
      | none => "reject"
    | _, _, _, _ => "reject"
  | ["optimize", g, m, pdu, k, items] =>
    match g.toNat?, m.toNat?, pdu.toNat?, k.toNat? with
    | some g, some m, some pdu, some k =>
      let specs := if items == "-" then [] else items.splitOn ","
      let parsed := (List.range specs.length).zip specs |>.mapM fun (n, spec) =>
        match (spec.splitOn ".").mapM String.toNat? with
        | some [a, d, o, b, l] => some ({ area := a, db := d, offset := o, bit := b, length := l, index := n } :
            Optimizer.ReadItem)
        | _ => none
      match parsed with
      | some is =>
        let block (b : Optimizer.ReadBlock) : String :=
          s!"{b.area}.{b.db}.{b.start}.{b.length}." ++ String.intercalate "+" (b.items.map (toString ·.index))
        verdict ((Optimizer.plan g m pdu k is).map fun p => String.intercalate "/" (p.map block))
      | none => "reject"
    | _, _, _, _ => "reject"
  | ["partnerack", hex] =>
    match payload hex with
    | some data =>
      match Partner.decodeAck data.toList with
      | .ok a => verdict [toString a.pduRef, toString a.sequence, toString a.errorCode]
      | .error _ => "reject"
    | none => "reject"
  | _ => "reject"

def main : IO UInt32 := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    stdout.putStrLn (run line.trimAscii.toString)
  stdout.flush
  return 0
