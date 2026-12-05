# Prints, for every statement lock (`#guard_msgs in` followed by `#check @name` or `#print name`)
# whose expected message elides more than a proof term, the file, the locked name and the line of
# the message. An elided proof term prints as `⋯` in argument position (`f ⋯`, `⋯.field`,
# `:= ⋯`); an elided proposition or type shows as a bare `⋯` line, `→ ⋯`, `⋯ →`, `, ⋯` at the end
# of a binder list or a line, `: ⋯`, or `⋯` as an operand of `≤`, `∧`, `∨` or `¬`.
/^\/--$/ { inblock = 1; n = 0; next }
inblock && /^-\/$/ { inblock = 0; pending = 1; next }
inblock { lines[++n] = $0; next }
pending && /^#guard_msgs/ { next }
pending && ($1 == "#check" || ($1 == "#print" && $2 != "axioms")) {
  name = $2; sub(/^@/, "", name)
  for (i = 1; i <= n; i++) {
    l = lines[i]
    if (l ~ /^[[:space:]]*⋯[[:space:]]*$/ || l ~ /→ ⋯/ || l ~ /⋯ →/ || l ~ /, ⋯[[:space:]]*$/ ||
        l ~ /, ⋯ →/ || l ~ /: ⋯/ || l ~ /⋯ ≤/ || l ~ /≤ ⋯/ || l ~ /∧ ⋯/ ||
        l ~ /⋯ ∧/ || l ~ /∨ ⋯/ || l ~ /⋯ ∨/ || l ~ /¬ ?⋯/) {
      print FILENAME ": " name ": " l
      break
    }
  }
  pending = 0; next
}
{ pending = 0 }
