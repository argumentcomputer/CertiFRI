# Prints `file:line: token` for every occurrence, in Lean code, of a token the proofs must not use:
# `maxHeartbeats`, `synthInstance.max…`, `native_decide`, `sorry`, `implemented_by`. Comments
# (`--` to the end of the line, nested `/- … -/` blocks, docstrings included), string literals and
# the character literal `'"'` are skipped; a token counts only when it is not part of a longer
# identifier. Run with LC_ALL=C; the lexer state is reset at the start of every file.
function ident(c) { return c ~ /[A-Za-z0-9_.'!?]/ }
function bounded(line, i, tok,   before, after) {
  before = i > 1 ? substr(line, i - 1, 1) : ""
  if (before != "" && ident(before)) return 0
  if (tok ~ /^synthInstance/) return 1
  after = substr(line, i + length(tok), 1)
  return after == "" || !ident(after)
}
FNR == 1 { depth = 0; instr = 0 }
{
  line = $0; i = 1
  while (i <= length(line)) {
    rest = substr(line, i)
    if (depth > 0) {
      if (!match(rest, /\/-|-\//)) break
      t = substr(rest, RSTART, 2)
      depth += t == "/-" ? 1 : -1
      i += RSTART + 1
      continue
    }
    if (instr) {
      if (!match(rest, /\\.|"/)) break
      if (substr(rest, RSTART, 1) == "\"") instr = 0
      i += RSTART + RLENGTH - 1
      continue
    }
    if (!match(rest, /--|\/-|"|'"'|'\\"'|maxHeartbeats|synthInstance\.max|native_decide|sorry|implemented_by/))
      break
    t = substr(rest, RSTART, RLENGTH); p = i + RSTART - 1
    i = p + RLENGTH
    if (t == "--") break
    if (t == "/-") depth = 1
    else if (t == "\"") instr = 1
    else if (t ~ /^'/) continue
    else if (bounded(line, p, t)) print FILENAME ":" FNR ": " t
  }
}
