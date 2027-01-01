import Cryptix.CertiAkita.BookSpongeDraw
import Cryptix.CertiAkita.BookSpongeGrind

/-!
# Standalone fp128_dense BLAKE2b-512 transcript operations

The caller owns protocol framing, the public statement and the proof
cursor. Use BookSponge.init with the original session bytes, then
absorb exactly the protocol's encoded messages in order.
-/
