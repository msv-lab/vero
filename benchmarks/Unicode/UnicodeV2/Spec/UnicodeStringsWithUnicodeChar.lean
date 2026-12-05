import UnicodeV2.Impl.Unicode
import UnicodeV2.Harness

/-!
# Unicode.Spec.UnicodeStringsWithUnicodeChar

Specifications for the `--unicode-char:true` Unicode string conversion API.
Each `spec_*` is a property over an arbitrary `impl : RepoImpl`; theorem stubs
live in `Unicode/Proof/UnicodeStringsWithUnicodeChar.lean`.

In the `--unicode-char:true` mode, Lean `String` values are sequences of valid
Unicode scalar values (surrogates are excluded by the `Char` type). The specs
here capture the invariant that every `Char` is a Unicode scalar value and every
`ScalarValue` is a valid `Char` code point.

DO NOT MODIFY — this file is frozen curator-given content.
-/

/-- Every Lean Char (--unicode-char:true mode) is a valid Unicode scalar value:
    its code point is at most U+10FFFF and is not a surrogate. -/
def spec_char_is_unicode_scalar_value (_impl : RepoImpl) : Prop :=
  ∀ (c : Char),
    let v := c.val.toNat
    v ≤ 0x10FFFF ∧ (v < HIGH_SURROGATE_MIN ∨ v > LOW_SURROGATE_MAX)

/-- Every Unicode ScalarValue corresponds to a valid Lean Char code point:
    its value is either in [0, 0xD7FF] or [0xE000, 0x10FFFF]. -/
def spec_scalar_value_is_char (_impl : RepoImpl) : Prop :=
  ∀ (sv : ScalarValue),
    let v := sv.val.val
    (v < 0xD800 ∨ 0xE000 ≤ v) ∧ v < 0x110000

/-- Helper coverage spec: UTF-8 encoding then decoding recovers the original
    `--unicode-char:true` string. -/
def spec_uniChar_utf8_roundtrip (impl : RepoImpl) : Prop :=
  ∀ (s : String) (bs : List UInt8),
    impl.unicodeV2.uniCharToUTF8Checked s = some bs →
    impl.unicodeV2.uniCharFromUTF8Checked bs = some s

/-- Helper coverage spec: UTF-16 encoding then decoding recovers the original
    `--unicode-char:true` string. -/
def spec_uniChar_utf16_roundtrip (impl : RepoImpl) : Prop :=
  ∀ (s : String) (ws : List UInt16),
    impl.unicodeV2.uniCharToUTF16Checked s = some ws →
    impl.unicodeV2.uniCharFromUTF16Checked ws = some s

/-- Explicit UTF-16 code units for one scalar according to Unicode Table 3-5. -/
def spec_helper_uniChar_utf16_units (c : Char) : List UInt16 :=
  let scalar := c.val.toNat
  if scalar < 0x10000 then
    [scalar.toUInt16]
  else
    let offset := scalar - 0x10000
    [(0xD800 + offset / 0x400).toUInt16, (0xDC00 + offset % 0x400).toUInt16]

/-- Every Unicode string encodes successfully to its standard UTF-8 bytes. -/
def spec_uniChar_to_utf8_exact (impl : RepoImpl) : Prop :=
  ∀ s : String, impl.unicodeV2.uniCharToUTF8Checked s = some s.toUTF8.data.toList

/-- Checked UTF-8 decoding produces the decoded string on well-formed input and rejects malformed bytes. -/
def spec_uniChar_from_utf8_exact (impl : RepoImpl) : Prop :=
  ∀ bs : List UInt8, impl.unicodeV2.uniCharFromUTF8Checked bs = String.fromUTF8? ⟨bs.toArray⟩

/-- Every Unicode string encodes successfully by concatenating its scalars' UTF-16 code units. -/
def spec_uniChar_to_utf16_exact (impl : RepoImpl) : Prop :=
  ∀ s : String, impl.unicodeV2.uniCharToUTF16Checked s =
    some (s.toList.flatMap spec_helper_uniChar_utf16_units)

/-- Checked UTF-16 decoding returns a string exactly when its scalar encodings form the input. -/
def spec_uniChar_from_utf16_exact (impl : RepoImpl) : Prop :=
  ∀ (ws : List UInt16) (s : String),
    impl.unicodeV2.uniCharFromUTF16Checked ws = some s ↔
      ws = s.toList.flatMap spec_helper_uniChar_utf16_units
