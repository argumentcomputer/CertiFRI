import Cryptix.CertiAkita.TerminalRequest
import Cryptix.CertiAkita.FoldRows

/-!
# Root challenges for a separate public disclosure certificate

Each slot reads one independently indexed 512-bit word. The caller
fixes the setup, shape, nonce policy, coefficient cap and slot count.
The request names the canonical opening context and both complete
vectors of authenticated inner images and partials.
-/

namespace Cryptix.CertiAkita.RootBatch

variable {q : Nat} (p : Params q)

def challenge (u : TerminalBatch.Word) : FoldExtract.Challenge p :=
  fun i => TerminalBatch.sign u i.val

abbrev PathKey := Fin p.count → TerminalBatch.Pair q × TerminalBatch.Pair q
abbrev Key (tries : Nat) := TerminalBatch.Key p tries × PathKey p
abbrev Draw (tries k : Nat) := Key p tries × Fin k → TerminalBatch.Word

def pathKey (b : FoldExtract.Paths p) : PathKey p :=
  fun i => (((b.t i).re,(b.t i).im),((b.e i).re,(b.e i).im))

theorem pathKey_injective (a b : FoldExtract.Paths p)
    (h : pathKey p a = pathKey p b) : a = b := by
  have ht : a.t = b.t := by
    funext i
    have e := congrArg Prod.fst (congrFun h i)
    exact R.ext (congrArg Prod.fst e) (congrArg Prod.snd e)
  have he : a.e = b.e := by
    funext i
    have e := congrArg Prod.snd (congrFun h i)
    exact R.ext (congrArg Prod.fst e) (congrArg Prod.snd e)
  cases a
  cases b
  congr

def challenges {tries : Nat} (k : Nat) (G : Draw p tries k) (x : Key p tries) :
    Fin k → FoldExtract.Challenge p := fun i => challenge p (G (x,i))

end Cryptix.CertiAkita.RootBatch
