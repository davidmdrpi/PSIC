import PSIC.KeyExpansion

/-! One-use stratified-block extractor. Bit indices are little-endian within
each block. See `docs/STRATIFIED_EXTRACTOR.md` for the finite security proof. -/

namespace PSIC.StratifiedExtractor

open PSIC.BoundedStorageStat (Str)

abbrev Key := Fin 40 → Fin 32
abbrev PublicSeed := Str 30975

/-- The key selects one contiguous 768-bit block from each row. -/
def address (row : Fin 40) (column : Fin 32) (bit : Fin 768) : Fin 1000000 :=
  ⟨(row.val * 32 + column.val) * 768 + bit.val, by
    have := row.isLt
    have := column.isLt
    have := bit.isLt
    omega⟩

def diagonal (row : Fin 40) (bit : Fin 768) (out : Fin 256) : Fin 30975 :=
  ⟨row.val * 768 + bit.val + 255 - out.val, by
    have := row.isLt
    have := bit.isLt
    omega⟩

/-- Apply the public Toeplitz matrix to the concatenated sample. -/
def ext (key : Key) (seed : PublicSeed) (broadcast : Str 1000000) : Str 256 :=
  fun out =>
    ((Finset.univ : Finset (Fin 40 × Fin 768)).filter (fun p =>
      broadcast (address p.1 (key p.1) p.2) && seed (diagonal p.1 p.2 out))).card % 2 == 1

/-- The proposition established in the accompanying mathematical proof.
A Lean proof of this proposition remains open. -/
def FlatSourceGuarantee : Prop :=
  PSIC.KeyExpansion.Extracts ext (2 ^ 949870) (1 / 2 ^ 130)

end PSIC.StratifiedExtractor
